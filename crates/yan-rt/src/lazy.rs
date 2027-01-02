//! Top-level `Lazy` items in native code (RFC 0139 D2). Each item has a block the runtime keeps
//! for the process, by the item's index in the module: zeroed words the first time native code
//! asks for it, the state word and the value's words. The blocks the item's initializer takes and
//! has not freed when it returns, and the item's own block, hold its value, which lives until
//! `main` returns, so the `live: N` report does not count them (R1100).

use crate::os::HashSet;
#[allow(unused_imports)]
use crate::os::prelude::*;
use crate::os::{Condvar, Mutex, PoisonError, ThreadId};
use core::cell::Cell;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering::Acquire, Ordering::Relaxed};

/// The state of a block whose initializer runs (`yan-mir`'s `lower/once.rs`).
const CLAIMED: u64 = 1;

static ITEMS: Mutex<Items> = Mutex::new(Items {
    slots: Vec::new(),
    running: Vec::new(),
    waiting: Vec::new(),
});
/// An initializer has ended.
static ENDED: Condvar = Condvar::new();

/// What the threads that call into a library do with its items. A program's own tasks that read an
/// item share one thread.
struct Items {
    /// The block of each item, 0 before it is asked for.
    slots: Vec<usize>,
    /// The item of each initializer that runs, and its thread.
    running: Vec<(usize, ThreadId)>,
    /// The threads that wait for the initializer of an item.
    waiting: Vec<(ThreadId, usize)>,
}

impl Items {
    /// Whether the initializer of `item` can't end before `me` goes on: `me` runs it, or it waits
    /// for one that `me` runs.
    fn needs(&self, mut item: usize, me: ThreadId) -> bool {
        loop {
            let Some((_, by)) = self.running.iter().find(|(i, _)| *i == item) else {
                return false;
            };
            if *by == me {
                return true;
            }
            match self.waiting.iter().find(|(t, _)| t == by) {
                Some((_, next)) => item = *next,
                None => return false,
            }
        }
    }
}
/// The blocks that hold the value of some item.
static HELD: Held = Held::new();

/// Set for good once an initializer has started, before its thread takes a block.
static RAN: AtomicBool = AtomicBool::new(false);

crate::os::per_thread! {
    /// How many initializers this thread is running.
    static RUNNING: Cell<u32> = const { Cell::new(0) };
}

/// A set of blocks, with a flag set once one is held, so a program without items never takes
/// the lock to free a block.
struct Held {
    set: Mutex<Option<HashSet<usize>>>,
    any: AtomicBool,
}

impl Held {
    const fn new() -> Self {
        Held {
            set: Mutex::new(None),
            any: AtomicBool::new(false),
        }
    }

    fn hold(&self, p: usize) {
        self.any.store(true, Relaxed);
        let mut set = self.set.lock().unwrap_or_else(PoisonError::into_inner);
        set.get_or_insert_with(HashSet::new).insert(p);
    }

    #[inline]
    fn free(&self, p: usize) {
        if self.any.load(Relaxed) {
            self.remove(p);
        }
    }

    #[inline(never)]
    fn remove(&self, p: usize) {
        let mut set = self.set.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(s) = set.as_mut() {
            s.remove(&p);
        }
    }

    fn len(&self) -> usize {
        if !self.any.load(Relaxed) {
            return 0;
        }
        let set = self.set.lock().unwrap_or_else(PoisonError::into_inner);
        set.as_ref().map_or(0, HashSet::len)
    }
}

/// The block of item `index`, `words` zeroed words the first time any thread asks.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_lazy_slot(index: u64, words: u64) -> *mut u64 {
    let mut items = ITEMS.lock().unwrap_or_else(PoisonError::into_inner);
    let i = index as usize;
    if items.slots.len() <= i {
        items.slots.resize(i + 1, 0);
    }
    if items.slots[i] == 0 {
        let p = crate::abi::yan_rt_alloc(words) as usize;
        HELD.hold(p);
        items.slots[i] = p;
    }
    items.slots[i] as *mut u64
}

/// Waits while another thread runs the initializer of item `index` (R1323), so an item that is
/// then not set is one that its own initializer needs.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_lazy_wait(index: u64) {
    let mut items = ITEMS.lock().unwrap_or_else(PoisonError::into_inner);
    let i = index as usize;
    let Some(p) = items.slots.get(i).filter(|p| **p != 0) else {
        return;
    };
    // SAFETY: the block lives for the whole run, and its state word is only accessed atomically.
    let state = unsafe { AtomicU64::from_ptr(*p as *mut u64) };
    let me = crate::os::thread();
    while state.load(Acquire) == CLAIMED && !items.needs(i, me) {
        items.waiting.push((me, i));
        items = ENDED.wait(items).unwrap_or_else(PoisonError::into_inner);
        items.waiting.retain(|(t, _)| *t != me);
    }
}

/// The initializer of item `of - 1` starts on this thread, or with 0 the last one has ended and
/// its value is set.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_lazy_init(of: u64) {
    // The value lives for the whole run, so no handler of `alloc` serves it.
    crate::bound::lazy(of);
    let me = crate::os::thread();
    let mut items = ITEMS.lock().unwrap_or_else(PoisonError::into_inner);
    if of != 0 {
        RAN.store(true, Relaxed);
        RUNNING.with(|r| r.set(r.get() + 1));
        items.running.push((of as usize - 1, me));
        return;
    }
    RUNNING.with(|r| r.set(r.get().saturating_sub(1)));
    if let Some(k) = items.running.iter().rposition(|(_, t)| *t == me) {
        items.running.remove(k);
    }
    ENDED.notify_all();
}

/// This thread starts to work on an initializer's `par` block, or is done with it.
#[cfg(feature = "hosted")]
pub(crate) fn work(on: bool) {
    crate::bound::lazy(u64::from(on));
    RAN.store(true, Relaxed);
    RUNNING.with(|r| r.set(if on { r.get() + 1 } else { r.get() - 1 }));
}

/// Whether an initializer is running on this thread. An arm that it starts on a thread of its own
/// runs it too.
#[inline]
pub(crate) fn running() -> bool {
    RAN.load(Relaxed) && RUNNING.with(Cell::get) > 0
}

/// `heap::block_taken`: a block an initializer takes may hold its item's value.
#[inline]
pub(crate) fn taken(p: usize) {
    if running() {
        HELD.hold(p);
    }
}

/// `heap::block_freed`: a freed block holds nothing.
#[inline]
pub(crate) fn freed(p: usize) {
    HELD.free(p);
}

/// How many live blocks hold the value of an item.
pub(crate) fn held() -> usize {
    HELD.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_slot_is_made_once_and_zeroed() {
        let slot = yan_rt_lazy_slot(7, 2) as usize;
        assert_eq!(yan_rt_lazy_slot(7, 2) as usize, slot);
        // SAFETY: the block has two zeroed words.
        assert_eq!(unsafe { *(slot as *const u64) }, 0);
    }

    #[test]
    fn a_held_block_is_freed_once() {
        let held = Held::new();
        assert_eq!(held.len(), 0);
        held.hold(0x10);
        held.hold(0x20);
        held.free(0x20);
        held.free(0x30);
        assert_eq!(held.len(), 1);
        held.free(0x10);
        assert_eq!(held.len(), 0);
    }

    #[test]
    fn a_thread_waits_for_the_initializer_of_another() {
        let slot = yan_rt_lazy_slot(8, 1) as usize;
        // SAFETY: the block lives for the whole run.
        let state = unsafe { AtomicU64::from_ptr(slot as *mut u64) };
        state.store(CLAIMED, Relaxed);
        yan_rt_lazy_init(9);
        // Its own initializer is none to wait for.
        yan_rt_lazy_wait(8);
        std::thread::scope(|s| {
            let late = s.spawn(|| {
                yan_rt_lazy_wait(8);
                state.load(Acquire)
            });
            std::thread::sleep(std::time::Duration::from_millis(20));
            state.store(2, core::sync::atomic::Ordering::Release);
            yan_rt_lazy_init(0);
            assert_eq!(late.join().unwrap(), 2);
        });
    }

    #[test]
    fn two_initializers_that_need_each_other_are_found() {
        let (me, other) = std::thread::scope(|s| {
            let t = s.spawn(crate::os::thread);
            (crate::os::thread(), t.join().unwrap())
        });
        let mut items = Items {
            slots: vec![],
            running: vec![(0, me), (1, other)],
            waiting: vec![],
        };
        assert!(items.needs(0, me) && !items.needs(1, me) && !items.needs(2, me));
        items.waiting.push((other, 0));
        assert!(items.needs(1, me));
    }

    #[test]
    fn only_an_initializer_holds_what_it_takes() {
        assert!(!running());
        yan_rt_lazy_init(1);
        assert!(running());
        yan_rt_lazy_init(0);
        assert!(!running());
    }
}
