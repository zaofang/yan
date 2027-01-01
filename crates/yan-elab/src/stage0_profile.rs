//! What `yan check --stage0-profile` reports (10.4, R487): the steps of each evaluation at stage 0, at
//! the place that asks for it. One process checks for one command, so the record is the process's.

use std::collections::BTreeMap;
use std::sync::Mutex;

use yan_diag::Span;

/// The place and name of an evaluation: a file, line and column, and what is evaluated there.
type At = (String, u32, u32, String);

static RECORD: Mutex<Option<BTreeMap<At, Count>>> = Mutex::new(None);

/// The evaluations at one place: one for each instance, each element of a loop and so on.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Count {
    pub runs: u64,
    pub steps: u64,
}

/// Records each evaluation from now on.
pub fn start() {
    *RECORD.lock().expect("the profile") = Some(BTreeMap::new());
}

pub(crate) fn add(file: &str, at: Span, what: &str, steps: u64) {
    if let Some(r) = &mut *RECORD.lock().expect("the profile") {
        let c = r
            .entry((file.to_owned(), at.line, at.col, what.to_owned()))
            .or_default();
        c.runs += 1;
        c.steps += steps;
    }
}

/// What was recorded, in the order of the source, one line each, with a line for the sum.
pub fn report() -> String {
    let record = RECORD
        .lock()
        .expect("the profile")
        .take()
        .unwrap_or_default();
    let count = |n: u64, what: &str| format!("{n} {what}{}", if n == 1 { "" } else { "s" });
    let mut sum = Count::default();
    let mut out = String::new();
    for ((file, line, col, what), c) in record {
        sum.runs += c.runs;
        sum.steps += c.steps;
        let steps = count(c.steps, "step");
        out += &match c.runs {
            1 => format!("stage 0 {file}:{line}:{col} {what}: {steps}\n"),
            n => format!("stage 0 {file}:{line}:{col} {what}: {steps} in {n} evaluations\n"),
        };
    }
    out + &format!(
        "stage 0: {}, {}\n",
        count(sum.steps, "step"),
        count(sum.runs, "evaluation")
    )
}
