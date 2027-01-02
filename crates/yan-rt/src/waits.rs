//! What the clock or a signal decided in a run, as its trace file holds it (7.6, R342): how each
//! wait on a timer ended, each deadline that ended a wait, each cancellation point that found its
//! task cancelled by a drain, and which of several timers fired once every task was parked. Each
//! is an entry of capability `sched` in its task's stream, whose result is the count of polls
//! that led to it and its end. A replay takes them from the trace and never reads the clock.

use crate::bound::on_host;
#[allow(unused_imports)]
use crate::os::prelude::*;
use core::sync::atomic::{AtomicU8, Ordering::Relaxed};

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

/// What native code does with a wait, so one costs a run without a trace file a single load.
static MODE: AtomicU8 = AtomicU8::new(OFF);
const OFF: u8 = 0;
/// The run writes a trace file.
const RECORD: u8 = 1;
/// The run replays one.
const REPLAY: u8 = 2;

#[cfg(feature = "hosted")]
pub(crate) fn record() {
    MODE.store(RECORD, Relaxed);
}

#[cfg(feature = "hosted")]
pub(crate) fn replay() {
    MODE.store(REPLAY, Relaxed);
}

/// The run replays a trace file, so no wait of it reads the clock.
pub(crate) fn replaying() -> bool {
    MODE.load(Relaxed) == REPLAY
}

/// The running task polls `op`; in a replay, how often it has since the last entry of its stream.
pub(crate) fn poll(op: Op) -> i64 {
    match MODE.load(Relaxed) {
        RECORD => crate::replay::poll(op),
        REPLAY => return crate::replay::polled(op),
        _ => {}
    }
    0
}

/// `op` of the running task ended so.
pub(crate) fn ended(op: Op, end: End) {
    if MODE.load(Relaxed) == RECORD {
        let _heap = on_host();
        crate::replay::ended(&crate::sched::path(), op, end);
    }
}

/// The task to run of a block in the task `around` whose every task is parked, more than one of
/// them on a timer, as `timed` says: that of the earliest timer, `task`, or in a replay the one
/// that the trace names; none when it names none next.
pub(crate) fn woke(around: &[usize], task: usize, timed: impl Fn(usize) -> bool) -> Option<usize> {
    match MODE.load(Relaxed) {
        RECORD => crate::replay::ended(around, Op::Wake, End::At(task as i64)),
        REPLAY => {
            let Some((_, End::At(i))) = crate::replay::recorded(around, Op::Wake) else {
                return None;
            };
            let i = usize::try_from(i).ok().filter(|i| timed(*i))?;
            crate::replay::took(around);
            return Some(i);
        }
        _ => {}
    }
    Some(task)
}

/// In a replay, how `op` of the running task ended if it did at this poll: the next entry of its
/// stream, which is used up.
pub(crate) fn taken(op: Op, poll: Option<i64>) -> Option<End> {
    let _heap = on_host();
    let task = crate::sched::path();
    let (polls, end) = crate::replay::recorded(&task, op)?;
    if poll.is_some_and(|p| p != polls) {
        return None;
    }
    crate::replay::took(&task);
    Some(end)
}

/// In a replay, the poll at which `op` of the running task ends, if that is next in its stream.
pub(crate) fn ends_at(op: Op) -> Option<i64> {
    let _heap = on_host();
    crate::replay::recorded(&crate::sched::path(), op).map(|(poll, _)| poll)
}

/// In a replay, the status of `op`, which has to end here.
pub(crate) fn must_end(op: Op) -> u64 {
    let _heap = on_host();
    let end = taken(op, None).and_then(status);
    end.unwrap_or_else(|| crate::replay::wait_diverged(&crate::sched::path(), op))
}

/// The status of [`crate::chan`] of a wait that ended unfulfilled.
pub(crate) fn status(end: End) -> Option<u64> {
    Some(match end {
        End::Timeout => crate::chan::TIMEOUT,
        End::Cancelled => crate::chan::CANCELLED,
        End::Shutdown => crate::chan::SHUTDOWN,
        End::At(_) | End::Draining => return None,
    })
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
