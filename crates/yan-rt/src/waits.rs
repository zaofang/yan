//! What the clock or a signal decided in a run, as its trace file holds it (7.6, R342): how each
//! wait on a timer ended, each deadline that ended a wait, each cancellation point that found its
//! task cancelled by a drain, and which of several timers fired once every task was parked. Each
//! is an entry of capability `sched` in its task's stream, whose result is the count of polls
//! that led to it and its end. A replay takes them from the trace and never reads the clock.

#[allow(unused_imports)]
use crate::os::prelude::*;
use core::sync::atomic::{AtomicBool, Ordering::Relaxed};

use crate::tracewire::{INT, STR, TUPLE, from_outcome, outcome};
use crate::wire::Val;

/// The capability of the entries.
pub const CAPABILITY: &str = "sched";

/// What a task polled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// A `select` with a timer arm.
    Select,
    /// A cancellation point: a send, a receive or a wait on an atomic.
    Point,
    /// A call that waits on a busy actor.
    Call,
    /// `Scope.is_draining`.
    Draining,
    /// A wait that nothing but the deadline can end.
    Wait,
    /// The choice of a task when every one is parked and more than one has a timer.
    Wake,
}

impl Op {
    pub fn name(self) -> &'static str {
        match self {
            Op::Select => "select",
            Op::Point => "point",
            Op::Call => "call",
            Op::Draining => "draining",
            Op::Wait => "wait",
            Op::Wake => "wake",
        }
    }
}

/// How often a task has polled each [`Op`] since the last entry of its stream.
#[derive(Clone, Copy, Debug, Default)]
pub struct Polls([i64; 6]);

impl Polls {
    pub fn poll(&mut self, op: Op) -> i64 {
        self.0[op as usize] += 1;
        self.0[op as usize]
    }

    pub fn of(&self, op: Op) -> i64 {
        self.0[op as usize]
    }
}

/// How it ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    /// The arm of a `select` that was ready, or the task that was woken.
    At(i64),
    Timeout,
    Cancelled,
    /// The task outlived the cancel grace of its drained scope (R1128).
    Shutdown,
    Draining,
}

const NAMED: [(End, &str); 4] = [
    (End::Timeout, "timeout"),
    (End::Cancelled, "cancelled"),
    (End::Shutdown, "shutdown"),
    (End::Draining, "draining"),
];

/// The result of an entry.
pub fn encode(polls: i64, end: End) -> Vec<u8> {
    let end = match NAMED.iter().find(|(e, _)| *e == end) {
        Some((_, n)) => Val::Variant(STR, vec![Val::Str((*n).into())]),
        None => {
            let End::At(i) = end else {
                unreachable!("the other ends have names")
            };
            Val::Variant(INT, vec![Val::Int(i)])
        }
    };
    let polls = Val::Variant(INT, vec![Val::Int(polls)]);
    let both = Val::Variant(TUPLE, vec![Val::List(vec![polls, end])]);
    outcome(CAPABILITY, true, both)
}

/// The polls and the end in the result of an entry; none for bytes that [`encode`] did not give.
pub fn decode(bytes: &[u8]) -> Option<(i64, End)> {
    let (true, Val::Variant(TUPLE, f)) = from_outcome(bytes)? else {
        return None;
    };
    let [Val::List(both)] = f.as_slice() else {
        return None;
    };
    let [Val::Variant(INT, polls), Val::Variant(kind, end)] = both.as_slice() else {
        return None;
    };
    let [Val::Int(polls)] = polls.as_slice() else {
        return None;
    };
    let end = match (*kind, end.as_slice()) {
        (INT, [Val::Int(i)]) => End::At(*i),
        (STR, [Val::Str(s)]) => NAMED.iter().find(|(_, n)| n == s)?.0,
        _ => return None,
    };
    Some((*polls, end))
}

/// Whether native code records a trace file, so a poll costs a run without one a single load.
static ON: AtomicBool = AtomicBool::new(false);

#[cfg(feature = "hosted")]
pub(crate) fn record() {
    ON.store(true, Relaxed);
}

/// The running task polls `op`.
pub(crate) fn poll(op: Op) {
    if ON.load(Relaxed) {
        crate::replay::poll(op);
    }
}

/// `op` of the running task ended so.
pub(crate) fn ended(op: Op, end: End) {
    if ON.load(Relaxed) {
        crate::replay::ended(crate::sched::path(), op, end);
    }
}

/// The task that runs the block of the running task woke that one.
pub(crate) fn woke(task: usize) {
    if ON.load(Relaxed) {
        let mut around = crate::sched::path();
        around.pop();
        crate::replay::ended(around, Op::Wake, End::At(task as i64));
    }
}

/// `status` of [`crate::chan`], which ended `op` of the running task.
pub(crate) fn failed(op: Op, status: u64) -> u64 {
    let end = match status {
        crate::chan::TIMEOUT => End::Timeout,
        crate::chan::CANCELLED => End::Cancelled,
        crate::chan::SHUTDOWN => End::Shutdown,
        _ => return status,
    };
    ended(op, end);
    status
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_entry_reads_back() {
        let ends = NAMED.iter().map(|(e, _)| *e).chain([End::At(2)]);
        for end in ends {
            assert_eq!(decode(&encode(7, end)), Some((7, end)));
        }
        let unit = outcome(
            CAPABILITY,
            true,
            Val::Variant(crate::tracewire::UNIT, vec![]),
        );
        assert_eq!(decode(&unit), None);
    }
}
