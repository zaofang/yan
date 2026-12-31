//! Live heap bytes for the heap budget (R676), counted when a binary installs [`Counting`] as
//! its global allocator; otherwise [`live`] stays 0 and no heap budget trips.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};

static LIVE: AtomicUsize = AtomicUsize::new(0);
static BLOCKS: AtomicUsize = AtomicUsize::new(0);
static REPORT: AtomicBool = AtomicBool::new(false);

pub struct Counting;

/// Bytes needed for an allocation, if representable and within the caller's allowance.
pub fn checked_size(count: usize, width: usize, remaining: usize) -> Option<usize> {
    count
        .checked_mul(width)
        .filter(|&n| n <= remaining.min(isize::MAX as usize))
}

pub fn live() -> usize {
    LIVE.load(Relaxed)
}

/// Blocks handed to native code by the runtime ABI and not yet freed, but for those that hold
/// the value of a top-level `Lazy`, which lives until `main` returns (`crate::lazy`, R1100).
/// Independent of [`Counting`]: the interpreter never takes blocks, so this stays 0 there.
pub fn live_blocks() -> usize {
    BLOCKS.load(Relaxed).saturating_sub(crate::lazy::held())
}

/// Have [`crate::abi::yan_rt_exit`] print `live: N`, as `YAN_REPORT_LIVE` does: `yan run
/// --report-live` sets it, because a failing `main` exits from the runtime and never returns to
/// the caller that would print it.
pub fn report_live_at_exit() {
    REPORT.store(true, Relaxed);
}

pub(crate) fn reports_live_at_exit() -> bool {
    REPORT.load(Relaxed) || std::env::var_os("YAN_REPORT_LIVE").is_some()
}

/// Count the block at `p`; `release` frees it shallowly, should a panicking pool arm be
/// discarded while it still owns the block (`pool::arm_failed`).
pub fn block_taken(p: usize, release: unsafe fn(usize)) {
    BLOCKS.fetch_add(1, Relaxed);
    crate::pool::track(p, release);
    crate::lazy::taken(p);
}

pub fn block_freed(p: usize) {
    BLOCKS.fetch_sub(1, Relaxed);
    crate::pool::untrack(p);
    crate::lazy::freed(p);
}

/// Free a block that [`block_taken`] counted, without counting it twice.
pub(crate) fn block_released(p: usize, release: unsafe fn(usize)) {
    // SAFETY: `p` is a live block of the kind `release` frees.
    unsafe { release(p) };
    BLOCKS.fetch_sub(1, Relaxed);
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
    let p = layout(size, align).map_or(std::ptr::null_mut(), |l| unsafe { std::alloc::alloc(l) });
    if !p.is_null() {
        BLOCKS.fetch_add(1, Relaxed);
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
        (Some(l), Some(n)) => unsafe { std::alloc::realloc(p, l, n.size()) },
        _ => std::ptr::null_mut(),
    }
}

/// Give a block back to the heap.
/// # Safety
/// `p` is a live block of [`yan_rt_heap_alloc`] of `size` bytes and `align`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_heap_free(p: *mut u8, size: u64, align: u64) {
    if let Some(l) = layout(size, align) {
        // SAFETY: the caller's contract.
        unsafe { std::alloc::dealloc(p, l) };
        BLOCKS.fetch_sub(1, Relaxed);
    }
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(l) };
        if !p.is_null() {
            LIVE.fetch_add(l.size(), Relaxed);
        }
        p
    }

    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc_zeroed(l) };
        if !p.is_null() {
            LIVE.fetch_add(l.size(), Relaxed);
        }
        p
    }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) };
        LIVE.fetch_sub(l.size(), Relaxed);
    }

    unsafe fn realloc(&self, p: *mut u8, l: Layout, size: usize) -> *mut u8 {
        let q = unsafe { System.realloc(p, l, size) };
        if !q.is_null() {
            LIVE.fetch_add(size, Relaxed);
            LIVE.fetch_sub(l.size(), Relaxed);
        }
        q
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn blocks_count_up_and_down() {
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
