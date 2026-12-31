//! `pool` of a program with one thread: every `par` runs inline, in arm order.

use core::sync::atomic::AtomicBool;

#[unsafe(no_mangle)]
#[allow(non_upper_case_globals)]
pub static yan_rt_arms_ran: AtomicBool = AtomicBool::new(false);

pub(crate) fn arms_ran() -> bool {
    false
}

pub(crate) fn on_worker() -> bool {
    false
}

pub(crate) fn track(_p: usize, _release: unsafe fn(usize)) {}

pub(crate) fn untrack(_p: usize) {}

pub(crate) enum Container {
    List,
    Map,
}

/// # Safety
/// None: nothing is read.
pub(crate) unsafe fn track_container(_p: usize, _kind: Container) {}

pub(crate) fn capture(_to: crate::held::Stream, _bytes: &[u8]) -> bool {
    false
}

pub(crate) fn arm_failed(_kind: &str, _message: &str, _code: i32) {}

/// 0: no `par` runs on a pool.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_pool_begin(_n: u64) -> u64 {
    0
}

/// Never called, since [`yan_rt_pool_begin`] says no.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_pool_flag() -> *const u64 {
    unreachable!("a pool without threads")
}

/// Never called, since [`yan_rt_pool_begin`] says no.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_pool_stop() {
    unreachable!("a pool without threads")
}

/// Never called, since [`yan_rt_pool_begin`] says no.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_pool_wait(_n: u64) -> u64 {
    unreachable!("a pool without threads")
}

/// # Safety
/// Never called, since [`yan_rt_pool_begin`] says no.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_pool_run(_frame: *mut u64, _n: u64) -> i64 {
    unreachable!("a pool without threads")
}
