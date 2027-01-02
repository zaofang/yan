//! What the clock or a signal decides in a run (7.6, R342; `yan_rt::waits`): logged where a run
//! records a trace file, and taken from the file by its replay, which waits for nothing.

use std::collections::HashMap;

use yan_rt::waits::{CAPABILITY, End, Op, Polls, decode, encode};

use super::{Interp, Operand, R, Value, panic, panic_fields};
use crate::time::{advance_to, cut};

#[derive(Default)]
pub(crate) struct Waits {
    /// The path of the running task.
    pub(crate) task: Vec<usize>,
    /// The polls of each task since the last entry of its stream.
    polls: HashMap<Vec<usize>, Polls>,
}

impl Waits {
    /// The running task's stream has a new entry.
    pub(crate) fn entry(&mut self) {
        self.polls.remove(&self.task);
    }
}

impl Interp<'_> {
    /// The run replays a trace file.
    pub(crate) fn replaying(&self) -> bool {
        self.replays.first().is_some_and(|r| !r.made)
    }

    /// The running task polls `op`; how often it has since the last entry of its stream.
    pub(crate) fn poll(&mut self, op: Op) -> i64 {
        if !self.recs.to_file() && !self.replaying() {
            return 0;
        }
        let polls = self.waits.polls.entry(self.waits.task.clone());
        polls.or_default().poll(op)
    }

    /// `op` of the running task ended so, outside a replay.
    pub(crate) fn ended(&mut self, op: Op, end: End) -> R<()> {
        if !self.recs.to_file() {
            return Ok(());
        }
        let polls = self.waits.polls.get(&self.waits.task);
        self.log_wait(op, polls.map_or(0, |p| p.of(op)), end)
    }

    fn log_wait(&mut self, op: Op, polls: i64, end: End) -> R<()> {
        self.waits.entry();
        let (heap, limit) = (self.remaining_heap(), self.heap_limit());
        let result = encode(polls, end);
        self.recs
            .log_wait(&self.waits.task, op.name(), result, heap, limit)
    }

    /// In a replay, how `op` of the running task ended if it did at this poll: the next entry of
    /// its stream, which is used up.
    pub(crate) fn taken(&mut self, op: Op, poll: Option<i64>) -> R<Option<End>> {
        let Some((polls, end)) = self.recorded(op) else {
            return Ok(None);
        };
        if poll.is_some_and(|p| p != polls) {
            return Ok(None);
        }
        self.replays[0].skip(&self.waits.task);
        self.log_wait(op, polls, end)?;
        Ok(Some(end))
    }

    /// The next entry of the running task's stream, when it is one of `op`.
    fn recorded(&self, op: Op) -> Option<(i64, End)> {
        let (capability, name, result) = self.replays[0].next(&self.waits.task)?;
        (capability == CAPABILITY && name == op.name()).then(|| decode(result))?
    }

    /// In a replay, the end of `op` that must come next in the running task's stream.
    pub(crate) fn must_take<T>(&mut self, op: Op, end: Option<T>) -> R<T> {
        if let Some(end) = end {
            return Ok(end);
        }
        let task = crate::record::task_path(&self.waits.task);
        let (index, expected) = self.replays[0].expected(&self.waits.task);
        let got = format!("{CAPABILITY}.{}", op.name());
        panic_fields(
            "diverged",
            yan_rt::panic_text::diverged(index, &task, &expected, &got),
            vec![("index", Operand::Int(index as i128))],
        )
    }

    /// The failure of a wait that was cut short in the run.
    pub(crate) fn cut_failure(&mut self, end: End) -> R<Value> {
        self.failure_at(end, cut(self))
    }

    /// The failure of a wait that ended at `at` in the run. The clocks of `virtual` handlers go
    /// on to there, as they did.
    pub(crate) fn failure_at(&mut self, end: End, at: Option<i128>) -> R<Value> {
        if let Some(d) = at.filter(|_| !self.clocks.is_empty()) {
            advance_to(self, d)?;
        }
        self.failure(end)
    }

    /// The failure of a wait that ended so.
    pub(crate) fn failure(&self, end: End) -> R<Value> {
        let name = match end {
            End::Shutdown => return panic("shutdown"),
            End::Timeout => "Timeout",
            _ => "Cancelled",
        };
        self.shield_hit.set(self.shielded && end == End::Timeout);
        Ok(super::sync::std_failure("error", name))
    }

    /// In a replay, the poll at which the `select` of the running task ends, if that is next.
    pub(crate) fn select_ends(&self) -> Option<i64> {
        self.recorded(Op::Select).map(|(poll, _)| poll)
    }
}

/// How `failure` of a wait that nothing but the deadline or a drain could end is recorded.
pub(crate) fn end_of(failure: &Value) -> End {
    match failure {
        Value::Data { name, .. } if crate::std_origin::is(name, "error", "Timeout") => End::Timeout,
        _ => End::Cancelled,
    }
}
