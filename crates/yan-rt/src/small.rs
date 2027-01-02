//! The system's heap with the small blocks kept apart. Most blocks of a program are a text, a list or their headers,
//! of a few words and soon free again. Each thread keeps the free ones of a size in a list of their own, so that taking
//! or freeing one is a few instructions and no call. Larger blocks are the system's.
//!
//! A block belongs to no thread: it joins the list of the one that frees it. A thread keeps two batches of each size at
//! most and hands on the others, and all it has when it ends, to threads that need some. So the small blocks take as much
//! memory as the program had in use at once, and a few batches for each thread, whichever thread makes them and
//! whichever frees them. That memory stays with the process.

use alloc::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;
use core::ptr::null_mut;
use std::sync::atomic::{AtomicBool, Ordering, compiler_fence};

/// Sizes are rounded up to a multiple of this, which is also how small blocks are aligned.
const STEP: usize = 16;
/// The largest small block.
const MOST: usize = 256;
/// The classes of small blocks, by their size in steps. Nothing has no bytes: class 0 has those of class 1.
const CLASSES: usize = MOST / STEP + 1;
/// What small blocks are cut from, which the system brings in a page at a time.
const CHUNK: usize = 1 << 16;
/// The bytes of a batch that a thread hands on.
const BATCH: usize = 1 << 15;

const fn size_of_class(c: usize) -> usize {
    if c == 0 { STEP } else { c * STEP }
}

/// The blocks of a batch of class `c`.
const fn batch(c: usize) -> usize {
    BATCH / size_of_class(c)
}

/// The small blocks of one thread.
struct Blocks {
    /// The last one freed of each size, which starts with the address of the one before.
    free: [*mut u8; CLASSES],
    /// How many more `free` takes before it is a batch. It may be less than that, and never more.
    room: [usize; CLASSES],
    /// A whole batch of each size, or null, so that a thread at the edge of one does not hand it on and back.
    spare: [*mut u8; CLASSES],
    /// What is left of the chunk.
    next: *mut u8,
    left: usize,
    life: Life,
}

#[derive(Clone, Copy, PartialEq)]
enum Life {
    /// The thread has made and freed nothing yet: with no `room`, its first block comes to [`full`] or [`empty`].
    New,
    Runs,
    /// What it still frees is for other threads at once, since nothing comes after to hand it on.
    Ended,
}

impl Blocks {
    const NONE: Blocks = Blocks {
        free: [null_mut(); CLASSES],
        room: [0; CLASSES],
        spare: [null_mut(); CLASSES],
        next: null_mut(),
        left: 0,
        life: Life::New,
    };
}

/// What threads handed on: the batches of each size and the rests of chunks. Each block of a batch starts with the
/// address of the next one, and its first has that of the next batch in its second word. A rest starts with the
/// address of the next one and its own size.
struct Shared {
    taken: AtomicBool,
    batches: UnsafeCell<[*mut u8; CLASSES]>,
    rests: UnsafeCell<*mut u8>,
}

// SAFETY: only who has set `taken` reaches the cells, and the blocks in them are free.
unsafe impl Sync for Shared {}

static SHARED: Shared = Shared {
    taken: AtomicBool::new(false),
    batches: UnsafeCell::new([null_mut(); CLASSES]),
    rests: UnsafeCell::new(null_mut()),
};

/// Keeps other threads from what they share until [`go_on`]. The caller makes and frees no block between the two.
#[cfg(unix)]
pub(crate) fn hold() {
    SHARED.take();
}

#[cfg(unix)]
pub(crate) fn go_on() {
    SHARED.give();
}

impl Shared {
    /// Calls `f` with the batches and the rests while no other thread has them. It is a few instructions, so others
    /// wait for it by asking again; a lock of `std` may allocate on some systems.
    fn with<R>(&self, f: impl FnOnce(&mut [*mut u8; CLASSES], &mut *mut u8) -> R) -> R {
        self.take();
        // SAFETY: this thread has set `taken`, and `f` neither allocates nor panics.
        let out = unsafe { f(&mut *self.batches.get(), &mut *self.rests.get()) };
        self.give();
        out
    }

    fn take(&self) {
        while self.taken.swap(true, Ordering::Acquire) {
            std::thread::yield_now();
        }
    }

    fn give(&self) {
        self.taken.store(false, Ordering::Release);
    }

    /// Hands on the blocks that start at `p`, if any.
    fn put(&self, c: usize, p: *mut u8) {
        if !p.is_null() {
            // SAFETY: a free block has two words, and its batch is in no list but this one.
            self.with(|batches, _| unsafe {
                p.cast::<*mut u8>().add(1).write(batches[c]);
                batches[c] = p;
            });
        }
    }

    /// A batch of class `c`, or null.
    fn get(&self, c: usize) -> *mut u8 {
        self.with(|batches, _| {
            let p = batches[c];
            if !p.is_null() {
                // SAFETY: as in `put`.
                batches[c] = unsafe { p.cast::<*mut u8>().add(1).read() };
            }
            p
        })
    }

    fn put_rest(&self, p: *mut u8, left: usize) {
        if left > 0 {
            // SAFETY: a rest has a multiple of `STEP` bytes, which is two words.
            self.with(|_, rests| unsafe {
                p.cast::<*mut u8>().write(*rests);
                p.cast::<usize>().add(1).write(left);
                *rests = p;
            });
        }
    }

    fn get_rest(&self) -> Option<(*mut u8, usize)> {
        self.with(|_, rests| {
            let p = *rests;
            // SAFETY: as in `put_rest`.
            (!p.is_null()).then(|| unsafe {
                *rests = p.cast::<*mut u8>().read();
                (p, p.cast::<usize>().add(1).read())
            })
        })
    }
}

std::thread_local! {
    // It has no destructor, so that it costs nothing to reach and still works while others run.
    static MINE: UnsafeCell<Blocks> = const { UnsafeCell::new(Blocks::NONE) };
    static AT_END: AtEnd = const { AtEnd };
}

/// Hands on the blocks of a thread when it ends.
struct AtEnd;

impl Drop for AtEnd {
    fn drop(&mut self) {
        let mine = MINE.with(UnsafeCell::get);
        // SAFETY: nothing else has a reference to this thread's blocks.
        let had = unsafe { core::mem::replace(&mut *mine, Blocks::NONE) };
        // SAFETY: as above.
        unsafe { (*mine).life = Life::Ended };
        for c in 0..CLASSES {
            SHARED.put(c, had.free[c]);
            SHARED.put(c, had.spare[c]);
        }
        SHARED.put_rest(had.next, had.left);
    }
}

/// The list for blocks of `l`, or `None` when they are the system's.
#[inline(always)]
fn class(l: Layout) -> Option<usize> {
    (l.size() <= MOST && l.align() <= STEP).then(|| l.size().div_ceil(STEP))
}

/// Takes a block of class `c`; null when the system has no memory left.
#[inline(always)]
fn take(c: usize) -> *mut u8 {
    MINE.with(|m| {
        // SAFETY: this thread's alone, and no reference to it outlives the call.
        let b = unsafe { &mut *m.get() };
        let p = b.free[c];
        if p.is_null() {
            return empty(c);
        }
        // SAFETY: a free block starts with the address of the next one.
        b.free[c] = unsafe { p.cast::<*mut u8>().read() };
        b.room[c] += 1;
        p
    })
}

#[inline(always)]
fn give(p: *mut u8, c: usize) {
    // The next block may be this one, for elements of another size, which a program says are never in one place
    // (`selfhost/llvm/src/memory.yn`). That holds while a block lives: what it held is done with here, and no access
    // moves from one life to the other. It is an order for the compiler alone.
    compiler_fence(Ordering::SeqCst);
    MINE.with(|m| {
        // SAFETY: as in `take`.
        let b = unsafe { &mut *m.get() };
        if b.room[c] == 0 {
            return full(p, c);
        }
        b.room[c] -= 1;
        // SAFETY: the block is free and has room for an address.
        unsafe { p.cast::<*mut u8>().write(b.free[c]) };
        b.free[c] = p;
    });
}

/// This thread's blocks, which are handed on when it ends, or `None` when that has been.
///
/// The first use of `AT_END` may allocate on some systems, so the thread counts as running before.
fn running() -> Option<*mut Blocks> {
    let mine = MINE.with(UnsafeCell::get);
    // SAFETY: this thread's alone, and no reference to it is held here.
    unsafe {
        if (*mine).life == Life::New {
            (*mine).life = Life::Runs;
            if AT_END.try_with(|_| ()).is_err() {
                (*mine).life = Life::Ended;
            }
        }
        ((*mine).life == Life::Runs).then_some(mine)
    }
}

/// Frees a block of class `c` when `free` has no room for it.
#[cold]
#[inline(never)]
fn full(p: *mut u8, c: usize) {
    let Some(mine) = running() else {
        // SAFETY: the block is free and has room for an address.
        unsafe { p.cast::<*mut u8>().write(null_mut()) };
        return SHARED.put(c, p);
    };
    // SAFETY: as in `take`.
    let b = unsafe { &mut *mine };
    if !b.free[c].is_null() {
        SHARED.put(c, core::mem::replace(&mut b.spare[c], b.free[c]));
        b.free[c] = null_mut();
    }
    b.room[c] = batch(c);
    give(p, c);
}

/// A block of class `c` when `free` has none: from the spare batch, from one that a thread handed on, or new.
#[cold]
#[inline(never)]
fn empty(c: usize) -> *mut u8 {
    let Some(mine) = running() else {
        let p = SHARED.get(c);
        if p.is_null() {
            // SAFETY: the size is not 0.
            return unsafe {
                let l = Layout::from_size_align_unchecked(size_of_class(c), STEP);
                std::alloc::System.alloc(l)
            };
        }
        // SAFETY: a free block starts with the address of the next one.
        SHARED.put(c, unsafe { p.cast::<*mut u8>().read() });
        return p;
    };
    // SAFETY: as in `take`.
    let b = unsafe { &mut *mine };
    b.room[c] = batch(c);
    let mut p = core::mem::replace(&mut b.spare[c], null_mut());
    if p.is_null() {
        p = SHARED.get(c);
    }
    if p.is_null() {
        return cut(b, c);
    }
    (b.free[c], b.room[c]) = (p, 0);
    take(c)
}

/// A new block of class `c`.
fn cut(b: &mut Blocks, c: usize) -> *mut u8 {
    let size = size_of_class(c);
    while b.left < size {
        if b.left > 0 {
            // What is left is a block of a smaller class.
            let (p, c) = (b.next, b.left / STEP);
            b.left = 0;
            // SAFETY: nothing else has it, and it has room for an address.
            unsafe { p.cast::<*mut u8>().write(b.free[c]) };
            b.free[c] = p;
            b.room[c] = b.room[c].saturating_sub(1);
        }
        (b.next, b.left) = match SHARED.get_rest() {
            Some(rest) => rest,
            None => {
                // SAFETY: a chunk has a size.
                let p = unsafe { std::alloc::System.alloc(Layout::new::<[u128; CHUNK / 16]>()) };
                if p.is_null() {
                    return p;
                }
                #[cfg(test)]
                CHUNKS.fetch_add(1, Ordering::Relaxed);
                (p, CHUNK)
            }
        };
    }
    let p = b.next;
    // SAFETY: the chunk has `size` more bytes.
    b.next = unsafe { p.add(size) };
    b.left -= size;
    p
}

/// The chunks that the system gave.
#[cfg(test)]
static CHUNKS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// What the runtime allocates with.
pub(crate) struct System;

// SAFETY: a block is in no list while it is taken, and its layout says whose it is.
unsafe impl GlobalAlloc for System {
    #[inline]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        match class(l) {
            Some(c) => take(c),
            // SAFETY: the caller's contract.
            None => unsafe { std::alloc::System.alloc(l) },
        }
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        if class(l).is_none() {
            // SAFETY: the caller's contract.
            return unsafe { std::alloc::System.alloc_zeroed(l) };
        }
        // SAFETY: as above, and the block has `l.size()` bytes.
        unsafe {
            let p = self.alloc(l);
            if !p.is_null() {
                p.write_bytes(0, l.size());
            }
            p
        }
    }

    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        match class(l) {
            Some(c) => give(p, c),
            // SAFETY: the caller's contract.
            None => unsafe { std::alloc::System.dealloc(p, l) },
        }
    }

    unsafe fn realloc(&self, p: *mut u8, l: Layout, size: usize) -> *mut u8 {
        // SAFETY: the caller's contract: `size` at this alignment is a layout.
        let new = unsafe { Layout::from_size_align_unchecked(size, l.align()) };
        match (class(l), class(new)) {
            (Some(a), Some(b)) if a == b => p,
            // SAFETY: the caller's contract.
            (None, None) => unsafe { std::alloc::System.realloc(p, l, size) },
            // SAFETY: as above, and the two blocks are apart.
            _ => unsafe {
                let q = self.alloc(new);
                if !q.is_null() {
                    core::ptr::copy_nonoverlapping(p, q, l.size().min(size));
                    self.dealloc(p, l);
                }
                q
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A text of its own in each of many blocks, which others take and free in between.
    fn churn(seed: usize) {
        let mut held: Vec<Vec<u8>> = Vec::new();
        let mut x = seed;
        for i in 0..20_000 {
            x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let n = (x >> 40) % 300 + 1;
            let mut v = vec![i as u8; n];
            v.extend_from_slice(&[i as u8; 7]);
            held.push(v);
            if held.len() > 500 {
                let v = held.swap_remove((x >> 20) % 500);
                assert!(v.iter().all(|b| *b == v[0]));
            }
        }
        assert!(held.iter().all(|v| v.iter().all(|b| *b == v[0])));
    }

    #[test]
    fn no_block_is_taken_twice() {
        churn(1);
    }

    #[test]
    fn blocks_go_from_thread_to_thread() {
        for round in 0..4 {
            let ts: Vec<_> = (0..4)
                .map(|t| {
                    std::thread::spawn(move || {
                        churn(round * 4 + t);
                        vec![vec![t as u8; 40]; 100]
                    })
                })
                .collect();
            for (t, h) in ts.into_iter().enumerate() {
                let held = h.join().unwrap();
                assert!(held.iter().all(|v| v.iter().all(|b| *b == t as u8)));
            }
        }
    }

    /// What `f` makes the system give, in bytes, with what the tests beside it do.
    fn grows(f: impl FnOnce()) -> usize {
        let before = CHUNKS.load(Ordering::Relaxed);
        f();
        (CHUNKS.load(Ordering::Relaxed) - before) * CHUNK
    }

    /// Blocks of `n` bytes, each with a value of its own.
    fn blocks(count: usize, n: usize) -> Vec<Vec<u8>> {
        (0..count).map(|i| vec![i as u8; n]).collect()
    }

    /// 6 MB at a time, and 640 MB in all.
    #[test]
    fn what_a_thread_frees_that_makes_nothing_is_used_again() {
        let grown = grows(|| {
            for _ in 0..100 {
                let v = blocks(200_000, 32);
                std::thread::scope(|s| {
                    s.spawn(move || drop(v));
                });
            }
        });
        assert!(grown < 100 << 20, "{} MB", grown >> 20);
    }

    /// 240 MB through a queue of 100 blocks.
    #[test]
    fn what_a_thread_frees_that_stays_is_used_again() {
        let grown = grows(|| {
            let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<u8>>(100);
            std::thread::scope(|s| {
                s.spawn(move || {
                    for (i, v) in rx.into_iter().enumerate() {
                        assert!(v.iter().all(|b| *b == i as u8));
                    }
                });
                for i in 0..1_500_000_usize {
                    tx.send(vec![i as u8; 160]).unwrap();
                }
                drop(tx);
            });
        });
        assert!(grown < 100 << 20, "{} MB", grown >> 20);
    }

    /// A thread at the edge of a batch, and blocks of every size from what others left.
    #[test]
    fn batches_of_every_size_go_around() {
        for n in 0..=MOST {
            let edge = 2 * batch(n.div_ceil(STEP)) + 1;
            for count in [edge - 1, edge, edge + 1] {
                let v = blocks(count, n);
                let v = std::thread::spawn(move || {
                    assert!((0..).zip(&v).all(|(i, b)| b.iter().all(|x| *x == i as u8)));
                    drop(v);
                    blocks(count, n)
                });
                assert_eq!(v.join().unwrap().len(), count);
            }
        }
    }

    #[test]
    fn a_block_keeps_its_bytes_as_it_grows_and_shrinks() {
        let size = |n| Layout::from_size_align(n, 8).unwrap();
        // SAFETY: each block is used with the layout it has.
        unsafe {
            let mut p = System.alloc(size(8));
            p.cast::<u64>().write(77);
            let mut n = 8;
            for to in [16, 24, 200, 256, 257, 4000, 260, 256, 40, 8] {
                p = System.realloc(p, size(n), to);
                n = to;
                assert_eq!(p.cast::<u64>().read(), 77, "{to}");
            }
            System.dealloc(p, size(n));
        }
    }

    #[test]
    fn small_blocks_are_aligned_and_zeroed() {
        for (n, align) in [(1, 1), (24, 16), (100, 16), (64, 64), (4096, 4096)] {
            let l = Layout::from_size_align(n, align).unwrap();
            // SAFETY: each block is used with the layout it has.
            unsafe {
                let p = System.alloc(l);
                assert_eq!(p as usize % align, 0);
                p.write_bytes(0xFF, n);
                System.dealloc(p, l);
                let p = System.alloc_zeroed(l);
                assert!(core::slice::from_raw_parts(p, n).iter().all(|b| *b == 0));
                System.dealloc(p, l);
            }
        }
    }
}
