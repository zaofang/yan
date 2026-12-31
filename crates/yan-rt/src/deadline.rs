//! The deadline scopes open in the running task (9.4): each entry is the earliest monotonic
//! reading of the scopes up to it, so the innermost entry is the deadline in force. `sched`
//! keeps one stack per task and a task starts with its block's enclosing deadline.

#[allow(unused_imports)]
use crate::os::prelude::*;
use core::cell::RefCell;

use crate::timeabi::join;

/// An open scope: its instant, the count of enclosing `par` blocks whose cancellation it
/// holds (0 unless the scope is a shield), whether it is a shield, and its `std.scope` id.
pub(crate) type Stack = Vec<(i128, usize, bool, u64)>;

crate::os::per_thread! {
    static STACK: RefCell<Stack> = const { RefCell::new(Vec::new()) };
    /// Whether the deadline last read by an operation was a shield's own (R812).
    static HIT: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    /// Whether the instant last read by an operation was a drain's grace end, not a deadline.
    static DRAIN: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// The instant that cuts a wait short: the deadline in force, or the grace end of a drain around
/// the running task when that comes first (9.4).
pub fn current() -> Option<i128> {
    let limit = crate::scope::shield_limit();
    let deadline = STACK
        .with(|s| s.borrow().last().map(|e| (e.0, e.2)))
        .map(|(at, shield)| (limit.map_or(at, |l| l.min(at)), shield));
    let cancel = crate::scope::cancel_at().filter(|c| deadline.is_none_or(|d| *c < d.0));
    DRAIN.with(|d| d.set(cancel.is_some()));
    HIT.with(|h| h.set(cancel.is_none() && deadline.is_some_and(|d| d.1)));
    cancel.or(deadline.map(|d| d.0))
}

/// The deadline in force without drains, if a scope is open.
pub(crate) fn in_force() -> Option<i128> {
    let limit = crate::scope::shield_limit();
    STACK
        .with(|s| s.borrow().last().map(|e| e.0))
        .map(|at| limit.map_or(at, |l| l.min(at)))
}

/// The status of a wait that ended unfulfilled after [`current`]: `cancelled` when a drain's
/// grace end came before the deadline and has passed, else `timeout`.
pub(crate) fn cut_status(timeout: u64, cancelled: u64) -> u64 {
    if DRAIN.with(core::cell::Cell::get) && crate::scope::cancelled() {
        cancelled
    } else {
        timeout
    }
}

/// The id of the innermost scope open in the running task.
pub(crate) fn scope() -> Option<u64> {
    STACK.with(|s| s.borrow().last().map(|e| e.3))
}

/// The count of `par` blocks, from the outermost, whose cancellation a shield holds.
pub(crate) fn floor() -> usize {
    STACK.with(|s| s.borrow().iter().map(|e| e.1).max().unwrap_or(0))
}

pub(crate) fn take() -> Stack {
    STACK.with(|s| core::mem::take(&mut *s.borrow_mut()))
}

pub(crate) fn install(stack: Stack) {
    STACK.with(|s| *s.borrow_mut() = stack);
}

pub(crate) fn snapshot() -> Stack {
    STACK.with(|s| s.borrow().clone())
}

/// Open a scope ending at `(hi, lo)`; the lowest open depth seen by the function, as for
/// `yan_rt_sup_begin`.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_deadline_begin(low: u64, hi: i64, lo: i64) -> u64 {
    let id = crate::scope::open(false);
    STACK.with(|s| {
        let mut s = s.borrow_mut();
        let depth = s.len() as u64;
        let at = join(hi, lo);
        let at = s.last().map_or(at, |d| d.0.min(at));
        s.push((at, 0, false, id));
        low.min(depth)
    })
}

/// Open a shield ending at `(hi, lo)`: the instant replaces the deadline in force, and the
/// cancellation of the `par` blocks around the running task is held until it ends (R811).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_shield_begin(low: u64, hi: i64, lo: i64) -> u64 {
    let held = crate::sched::depth();
    let id = crate::scope::open(true);
    STACK.with(|s| {
        let mut s = s.borrow_mut();
        let depth = s.len() as u64;
        s.push((join(hi, lo), held, true, id));
        low.min(depth)
    })
}

/// Whether the last deadline an operation read was a shield's own, which a failure leaving the
/// shield reports as `ShieldTimeout`; reading clears it.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_shield_hit() -> u64 {
    u64::from(HIT.with(|h| h.take()))
}

/// End the innermost scope.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_deadline_end() {
    if let Some(e) = STACK.with(|s| s.borrow_mut().pop()) {
        crate::scope::close(e.3);
    }
}

/// End the scopes past the first `depth`.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_deadline_end_to(depth: u64) {
    let ended = STACK.with(|s| {
        let mut s = s.borrow_mut();
        let at = s.len().min(depth as usize);
        s.split_off(at)
    });
    ended.iter().for_each(|e| crate::scope::close(e.3));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_shield_replaces_the_deadline() {
        let low = yan_rt_deadline_begin(u64::MAX, 0, 20);
        yan_rt_shield_begin(low, 0, 90);
        assert_eq!(current(), Some(90));
        yan_rt_deadline_end_to(low);
        assert_eq!(current(), None);
    }

    #[test]
    fn a_nested_scope_keeps_the_earlier_deadline() {
        let low = yan_rt_deadline_begin(u64::MAX, 0, 50);
        yan_rt_deadline_begin(low, 0, 80);
        assert_eq!(current(), Some(50));
        yan_rt_deadline_end();
        yan_rt_deadline_begin(low, 0, 20);
        assert_eq!(current(), Some(20));
        yan_rt_deadline_end_to(low);
        assert_eq!(current(), None);
    }
}
