//! The process's heap: its live bytes for the heap budget (R676), counted once a tool asks for it
//! ([`count`]), and the handlers of `alloc` that a program binds (`crate::bound`).

use crate::os::System;
#[allow(unused_imports)]
use crate::os::prelude::*;
use alloc::alloc::{GlobalAlloc, Layout};
use core::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering::Relaxed};

use crate::bound::exhausted;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static BLOCKS: AtomicUsize = AtomicUsize::new(0);
static REPORT: AtomicBool = AtomicBool::new(false);

/// Bytes needed for an allocation, if representable and within the caller's allowance.
pub fn checked_size(count: usize, width: usize, remaining: usize) -> Option<usize> {
    count
        .checked_mul(width)
        .filter(|&n| n <= remaining.min(isize::MAX as usize))
}

/// The bytes that are live, 0 before [`count`]. A block from before it that is freed since makes
/// the count too low, never negative.
pub fn live() -> usize {
    (LIVE.load(Relaxed) as isize).max(0) as usize
}

/// Whether this process counts its blocks: [`UNKNOWN`] until the first one.
static COUNTS: AtomicU8 = AtomicU8::new(UNKNOWN);
const UNKNOWN: u8 = 0;
const YES: u8 = 1;
const NO: u8 = 2;

/// Counts `n` more blocks, or fewer, in a process that says how many live at its end. In any other the
/// count would only cost time.
#[inline]
fn blocks(n: isize) {
    match COUNTS.load(Relaxed) {
        NO => {}
        YES => {
            BLOCKS.fetch_add(n as usize, Relaxed);
        }
        _ => first(n),
    }
}

#[cold]
#[inline(never)]
fn first(n: isize) {
    COUNTS.store(if reports_live_at_exit() { YES } else { NO }, Relaxed);
    blocks(n);
}

/// Blocks handed to native code by the runtime ABI and not yet freed, but for those that hold
/// the value of a top-level `Lazy`, which lives until `main` returns (`crate::lazy`, R1100), in a
/// process that reports them.
/// Independent of [`count`]: the interpreter never takes blocks, so this stays 0 there.
pub fn live_blocks() -> usize {
    BLOCKS.load(Relaxed).saturating_sub(crate::lazy::held())
}

/// Have [`crate::abi::yan_rt_exit`] print `live: N`, as `YAN_REPORT_LIVE` does: `yan run
/// --report-live` sets it, because a failing `main` exits from the runtime and never returns to
/// the caller that would print it.
pub fn report_live_at_exit() {
    REPORT.store(true, Relaxed);
    COUNTS.store(YES, Relaxed);
}

pub(crate) fn reports_live_at_exit() -> bool {
    REPORT.load(Relaxed) || crate::os::var("YAN_REPORT_LIVE").is_some()
}

/// Count the block at `p`; `release` frees it shallowly, should a panicking pool arm be
/// discarded while it still owns the block (`pool::arm_failed`).
pub fn block_taken(p: usize, release: unsafe fn(usize)) {
    blocks(1);
    crate::pool::track(p, release);
    crate::lazy::taken(p);
}

pub fn block_freed(p: usize) {
    blocks(-1);
    crate::pool::untrack(p);
    crate::lazy::freed(p);
}

#[cfg(feature = "hosted")]
/// Free a block that [`block_taken`] counted, without counting it twice.
pub(crate) fn block_released(p: usize, release: unsafe fn(usize)) {
    // SAFETY: `p` is a live block of the kind `release` frees.
    unsafe { release(p) };
    blocks(-1);
    crate::lazy::freed(p);
}

/// Releases a block that is a `Box<T>`.
pub(crate) unsafe fn release_box<T>(p: usize) {
    // SAFETY: the caller's contract.
    drop(unsafe { Box::from_raw(p as *mut T) });
}

/// The layout of a block of `size` bytes that `core.mem.Global` holds or asks for, `None` when no
/// block can be that large.
fn layout(size: u64, align: u64) -> Option<Layout> {
    Layout::from_size_align(size.try_into().ok()?, align.try_into().ok()?).ok()
}

/// A block of the process's heap for `core.mem.Global` (R1286), or null when it has none left.
/// `size` is not 0 and `align` is a power of two (R1284).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_heap_alloc(size: u64, align: u64) -> *mut u8 {
    // SAFETY: the caller asks for at least one byte.
    let p = crate::bound::may_fail(|| {
        layout(size, align).map_or(core::ptr::null_mut(), |l| unsafe { alloc::alloc::alloc(l) })
    });
    if !p.is_null() {
        blocks(1);
    }
    p
}

/// The block `p` with `new` bytes, moved if it must be; null when the heap has none left, and then
/// `p` stays as it is.
/// # Safety
/// `p` is a live block of [`yan_rt_heap_alloc`] of `size` bytes and `align`; `new` is not 0.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_heap_remap(p: *mut u8, size: u64, align: u64, new: u64) -> *mut u8 {
    match (layout(size, align), layout(new, align)) {
        // SAFETY: the caller's contract, and a layout of `new` bytes exists.
        (Some(l), Some(n)) => {
            crate::bound::may_fail(|| unsafe { alloc::alloc::realloc(p, l, n.size()) })
        }
        _ => core::ptr::null_mut(),
    }
}

/// The first `n` bytes of the block `from` into the block `to`, written or not.
///
/// # Safety
/// Each block has `n` bytes, and they do not overlap.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_heap_copy(from: *const u8, to: *mut u8, n: u64) {
    // SAFETY: the caller's contract.
    unsafe { core::ptr::copy_nonoverlapping(from, to, n as usize) }
}

/// Give a block back to the heap.
/// # Safety
/// `p` is a live block of [`yan_rt_heap_alloc`] of `size` bytes and `align`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_heap_free(p: *mut u8, size: u64, align: u64) {
    if let Some(l) = layout(size, align) {
        // SAFETY: the caller's contract.
        unsafe { alloc::alloc::dealloc(p, l) };
        blocks(-1);
    }
}

/// The global allocator of every program that has the runtime in it: the system's, counted for a
/// tool that has a heap budget to keep, and asked of a handler where the program binds one.
pub struct Heap;

#[global_allocator]
static HEAP: Heap = Heap;

/// What an allocation has to do besides asking the system: nothing in most programs.
static MODE: AtomicU8 = AtomicU8::new(0);
const COUNTED: u8 = 1;
const ROUTED: u8 = 2;

/// Count the live bytes from here on. Blocks from before are not counted, and their frees are.
pub fn count() {
    MODE.fetch_or(COUNTED, Relaxed);
}

/// Whether `main` frees what it still holds when it returns. The system takes the memory of a program that ends, so
/// this is only for who looks at the heap afterwards: a report of the live blocks, the next run of `--explore`, and a
/// program's own handler of `alloc`. A program without an operating system may be entered again.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_frees_at_exit() -> i64 {
    #[cfg(feature = "hosted")]
    let ends = !crate::explore::active();
    #[cfg(not(feature = "hosted"))]
    let ends = false;
    i64::from(!ends || MODE.load(Relaxed) & ROUTED != 0 || reports_live_at_exit())
}

/// Some handler of `alloc` is bound, or was and may have blocks.
pub(crate) fn routed() {
    MODE.fetch_or(ROUTED, Relaxed);
}

fn counted(more: usize, less: usize) {
    if MODE.load(Relaxed) & COUNTED != 0 {
        LIVE.fetch_add(more.wrapping_sub(less), Relaxed);
    }
}

// SAFETY: each block is the system's, or a handler's that `bound` asks again for it.
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let mode = MODE.load(Relaxed);
        if mode == 0 {
            return exhausted(unsafe { System.alloc(l) });
        }
        let p = match mode & ROUTED {
            0 => exhausted(unsafe { System.alloc(l) }),
            _ => unsafe { crate::bound::alloc(l) },
        };
        counted(if p.is_null() { 0 } else { l.size() }, 0);
        p
    }

    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        if MODE.load(Relaxed) & ROUTED == 0 {
            let p = exhausted(unsafe { System.alloc_zeroed(l) });
            counted(if p.is_null() { 0 } else { l.size() }, 0);
            return p;
        }
        let p = unsafe { self.alloc(l) };
        if !p.is_null() {
            unsafe { p.write_bytes(0, l.size()) };
        }
        p
    }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        match MODE.load(Relaxed) & ROUTED {
            0 => unsafe { System.dealloc(p, l) },
            _ => unsafe { crate::bound::dealloc(p, l) },
        }
        counted(0, l.size());
    }

    unsafe fn realloc(&self, p: *mut u8, l: Layout, size: usize) -> *mut u8 {
        let q = match MODE.load(Relaxed) & ROUTED {
            0 => exhausted(unsafe { System.realloc(p, l, size) }),
            _ => unsafe { crate::bound::realloc(p, l, size) },
        };
        if !q.is_null() {
            counted(size, l.size());
        }
        q
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn blocks_count_up_and_down() {
        super::report_live_at_exit();
        let n = super::live_blocks();
        super::block_taken(0, super::release_box::<u8>);
        assert_eq!(super::live_blocks(), n + 1);
        super::block_freed(0);
        assert_eq!(super::live_blocks(), n);
    }
}

#[cfg(test)]
#[test]
fn allocation_size_rejects_overflow_and_an_exhausted_allowance() {
    assert_eq!(checked_size(3, 4, 12), Some(12));
    assert_eq!(checked_size(3, 4, 11), None);
    assert_eq!(checked_size(usize::MAX, 2, usize::MAX), None);
}
