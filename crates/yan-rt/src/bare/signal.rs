//! `signal` of a program that has the machine to itself: no signal comes.

pub(crate) fn observe(_now: impl FnOnce() -> i128) {}

pub(crate) fn root_cancel_at() -> Option<i128> {
    None
}

pub(crate) fn sleep(ns: u64) {
    crate::os::sleep(ns);
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_signals() {}
