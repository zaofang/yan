//! `metrics` handlers for native code. A handler is its sink: stderr 0 (the default), stdout 1,
//! discard 2, with [`MADE`] set on one a program made rather than the ambient default. Each
//! record is one `metric=KIND name=NAME value=V` line.

#[allow(unused_imports)]
use crate::os::prelude::*;
use crate::record_text::metric_line;
use crate::replay::{Run, Slot, begin, end};

const STDOUT: i64 = 1;
const DISCARD: i64 = 2;
/// Set on a handler made by `metrics_stdout()`, `metrics_stderr()` or `discard_metrics()`.
pub const MADE: i64 = 4;

pub const COUNTER: i64 = 0;
pub const GAUGE: i64 = 1;
pub const HISTOGRAM: i64 = 2;

pub fn record(h: i64, kind: i64, name: &str, value: &str) {
    if let Some((to, line)) = record_out(h, kind, name, value) {
        crate::held::write(to, format!("{line}\n").as_bytes());
    }
}

/// The stream a record through handler `h` writes to and its line, or `None` when `h`
/// discards it: what every engine writes, or holds in a plain `par` (R1515).
pub fn record_out(
    h: i64,
    kind: i64,
    name: &str,
    value: &str,
) -> Option<(crate::held::Stream, String)> {
    let sink = h & !MADE;
    if sink == DISCARD {
        return None;
    }
    let kind = ["counter", "gauge", "histogram"][kind.clamp(0, 2) as usize];
    let to = if sink == STDOUT {
        crate::held::Stream::Out
    } else {
        crate::held::Stream::Err
    };
    Some((to, metric_line(kind, name, value)))
}

/// The handler a trace header names, as the interpreter names it: `MetricsHandler` for a made
/// handler, `live` for the ambient default (#3501).
fn binding(h: i64) -> &'static str {
    if h & MADE != 0 {
        "MetricsHandler"
    } else {
        "live"
    }
}

/// One hooked sample: the live record, or the recorded one under `replay`. 1 when the replay
/// diverged.
fn op(h: i64, name: &str, op: &str, kind: i64, arg: Slot, value: &str) -> i64 {
    match begin(h, "metrics", op, &[Slot::Str(name), arg]) {
        Run::Live(digest) => {
            record(h, kind, name, value);
            end(h, digest, "metrics", op, binding(h), Slot::Unit);
            0
        }
        Run::Replayed(..) => 0,
        Run::Diverged => 1,
    }
}

/// # Safety
/// `name` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_metrics_counter(h: i64, name: *const String, delta: i64) -> i64 {
    // SAFETY: the caller's contract.
    op(
        h,
        unsafe { &*name },
        "counter",
        COUNTER,
        Slot::Int(delta),
        &delta.to_string(),
    )
}

/// A gauge (`kind` 1) or histogram (`kind` 2) sample.
///
/// # Safety
/// `name` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_metrics_float(
    h: i64,
    kind: i64,
    name: *const String,
    v: f64,
) -> i64 {
    let o = ["counter", "gauge", "histogram"][kind.clamp(0, 2) as usize];
    // SAFETY: the caller's contract.
    op(
        h,
        unsafe { &*name },
        o,
        kind,
        Slot::Float(v),
        &format!("{v:?}"),
    )
}
