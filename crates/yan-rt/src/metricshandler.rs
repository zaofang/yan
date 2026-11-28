//! `metrics` handlers for native code. A handler is its sink: stderr 0 (the default), stdout 1,
//! discard 2. Each record is one `metric=KIND name=NAME value=V` line.

use crate::abi::yan_rt_print;
use std::io::Write as _;

const STDOUT: i64 = 1;
const DISCARD: i64 = 2;

pub const COUNTER: i64 = 0;
pub const GAUGE: i64 = 1;
pub const HISTOGRAM: i64 = 2;

pub fn record(sink: i64, kind: i64, name: &str, value: &str) {
    if sink == DISCARD {
        return;
    }
    let kind = ["counter", "gauge", "histogram"][kind.clamp(0, 2) as usize];
    let line = format!("metric={kind} name={name} value={value}");
    if sink == STDOUT {
        // SAFETY: a line of UTF-8.
        unsafe { yan_rt_print(line.as_ptr(), line.len()) };
    } else {
        let _ = writeln!(std::io::stderr(), "{line}");
    }
}

/// # Safety
/// `name` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_metrics_counter(h: i64, name: *const String, delta: i64) {
    // SAFETY: the caller's contract.
    record(h, COUNTER, unsafe { &*name }, &delta.to_string());
}

/// A gauge (`kind` 1) or histogram (`kind` 2) sample.
///
/// # Safety
/// `name` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_metrics_float(h: i64, kind: i64, name: *const String, v: f64) {
    // SAFETY: the caller's contract.
    record(h, kind, unsafe { &*name }, &format!("{v:?}"));
}
