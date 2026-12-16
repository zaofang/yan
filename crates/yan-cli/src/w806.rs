//! W806 on a branch is kept only when the branch is the example's only source of its result
//! (RFC 0091 D1): the `ex` lines of the function are rerun with the condition replaced by
//! `False`, and a warning whose examples still hold is dropped. Anything that cannot be
//! rerun keeps the warning, unless the module has errors of its own: then it waits until the
//! module compiles (R1447). A branch without which a safety check stops the example is a
//! validity guard and is dropped too (R1431).

use yan_db::{Database, Loaded};
use yan_diag::{Diagnostic, Severity};
use yan_interp::{Limits, Stop};

use crate::mcp::Budget;
use std::time::Instant;

use crate::examples::{self, Kind};

const BRANCH: &str = "this branch special-cases an `ex` input";

/// Panic kinds (8.3) of the checks the language makes on an operation, not ones the code states.
const GUARDED: [&str; 7] = [
    "overflow",
    "div_zero",
    "bounds",
    "shape",
    "value",
    "conversion",
    "contract",
];

/// What rerunning a W806 warning's `ex` lines shows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// The examples still hold without the branch, or the branch only keeps the body away from a
    /// failing safety check (R1431): the warning is dropped.
    Redundant,
    /// The warning stands: the examples stop holding without the branch, or it is not a branch
    /// warning (lookups keep the static rule, R1096).
    Confirmed,
    /// Nothing was rerun (no budget, an untrusted root, or a variant that does not load): the
    /// warning is kept, but it is no evidence that the special case is real.
    Unconfirmed,
}

/// `diags` without the W806 warnings on `if` conditions that the rest of the body makes redundant,
/// nor those that cannot be rerun while the module has errors (`waits`).
pub fn confirm(
    file: &str,
    src: &str,
    diags: Vec<Diagnostic>,
    mut budget: Option<&mut Budget>,
) -> Vec<Diagnostic> {
    let broken = has_errors(&diags);
    diags
        .into_iter()
        .filter(|d| !waits(status(file, src, d, budget.as_deref_mut()), broken))
        .collect()
}

/// Whether `diags` hold an error, so the module's examples cannot run.
pub fn has_errors(diags: &[Diagnostic]) -> bool {
    diags.iter().any(|d| d.severity == Severity::Error)
}

/// Whether a W806 warning of this status is held back: it is redundant, or nothing was rerun
/// while the module has errors (`broken`), which is no evidence either way until it compiles
/// (R1447).
pub fn waits(s: Status, broken: bool) -> bool {
    s == Status::Redundant || (broken && s == Status::Unconfirmed)
}

/// The [`Status`] of `d`, a diagnostic of `src`, rerunning examples only within `budget`.
pub fn status(file: &str, src: &str, d: &Diagnostic, budget: Option<&mut Budget>) -> Status {
    if d.code != "W806" || !d.message.contains(BRANCH) {
        return Status::Confirmed;
    }
    match budget {
        None => Status::Unconfirmed,
        Some(budget) => rerun(file, src, d, budget),
    }
}

fn offset(src: &str, line: u32, col: u32) -> Option<usize> {
    let start = src
        .split_inclusive('\n')
        .take(line.checked_sub(1)? as usize)
        .map(str::len)
        .sum::<usize>();
    let text = src[start..].split('\n').next()?;
    let at = text
        .char_indices()
        .nth(col.checked_sub(1)? as usize)
        .map_or(text.len(), |(i, _)| i);
    Some(start + at)
}

fn rerun(file: &str, src: &str, d: &Diagnostic, budget: &mut Budget) -> Status {
    if budget.steps == 0 || budget.wall.is_zero() {
        return Status::Unconfirmed;
    }
    // The warning's span is the start of the condition; it runs to the `:` that ends the line.
    let Some(a) = offset(src, d.span.line, d.span.col) else {
        return Status::Unconfirmed;
    };
    let eol = src[a..].find('\n').map_or(src.len(), |n| a + n);
    let Some(colon) = src[a..eol].rfind(':') else {
        return Status::Unconfirmed;
    };
    let variant = format!("{}False{}", &src[..a], &src[a + colon..]);
    let (text, exs) = examples::augment(file, &variant, false);
    let mine: Vec<_> = exs
        .iter()
        .filter(|x| matches!(x.kind, Kind::Holds) && x.func == d.item)
        .collect();
    if mine.is_empty() {
        return Status::Unconfirmed;
    }
    let mut db = Database::new(false, false);
    let f = db.file(std::path::Path::new(file), &text);
    let Ok(Loaded::Ready(m, _, _)) = yan_db::load(&db, f) else {
        return Status::Unconfirmed;
    };
    // The function as written, loaded only if an example fails without the branch.
    let (whole, _) = examples::augment(file, src, false);
    let mut odb = Database::new(false, false);
    let of = odb.file(std::path::Path::new(file), &whole);
    for x in mine {
        let without = run(m, &x.name, x.panics.is_none(), budget);
        match without {
            Outcome::Holds | Outcome::Guard => {}
            Outcome::Unknown => return Status::Unconfirmed,
            // An example that fails without the branch confirms the warning, but only if it holds
            // with the branch: one that does not hold either way is no evidence (R1432).
            Outcome::Fails | Outcome::Stopped => {
                let Ok(Loaded::Ready(o, _, _)) = yan_db::load(&odb, of) else {
                    return Status::Unconfirmed;
                };
                match run(o, &x.name, x.panics.is_none(), budget) {
                    Outcome::Holds if matches!(without, Outcome::Fails) => {
                        return Status::Confirmed;
                    }
                    Outcome::Holds | Outcome::Unknown => return Status::Unconfirmed,
                    Outcome::Fails | Outcome::Guard | Outcome::Stopped => {}
                }
            }
        }
    }
    Status::Redundant
}

/// What one `ex` line of a module does.
#[derive(Clone, Copy)]
enum Outcome {
    Holds,
    /// The line is false: it stops at the appended function's own `assert`.
    Fails,
    /// A safety check of the body stops it: without the branch the body leaves its domain, so the
    /// branch is a validity guard (R1431). An `assert` the body states itself is not one.
    Guard,
    /// Another panic, such as an `assert` the body states itself.
    Stopped,
    /// A budget ran out or a construct is unsupported: no result either way.
    Unknown,
}

fn run(m: &yan_core::ast::Module, name: &str, plain: bool, budget: &mut Budget) -> Outcome {
    if budget.steps == 0 || budget.wall.is_zero() {
        return Outcome::Unknown;
    }
    let mut steps = 0;
    let start = Instant::now();
    let r = yan_interp::test_metered(
        m,
        m,
        name,
        budget.limits(Limits::default()),
        &mut std::io::sink(),
        &mut steps,
    );
    budget.spend(steps, start.elapsed());
    match r {
        Ok(true) => Outcome::Holds,
        Ok(false) => Outcome::Fails,
        Err(Stop::Panic(p))
            if plain && p.kind == "assert" && p.trace.first().is_some_and(|f| f.item == name) =>
        {
            Outcome::Fails
        }
        Err(Stop::Panic(p)) if GUARDED.contains(&p.kind.as_str()) => Outcome::Guard,
        Err(Stop::Panic(_)) => Outcome::Stopped,
        Err(_) => Outcome::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn w806(src: &str) -> Vec<String> {
        let mut db = Database::new(false, false);
        let f = db.file(
            std::path::Path::new("t.yag"),
            &examples::augment("t.yag", src, false).0,
        );
        let all = yan_ide::diagnostics(&db, f).expect("diagnostics");
        let all = examples::remap("t.yag", all, &examples::augment("t.yag", src, false).1);
        let mut budget = crate::mcp::PER_CALL;
        confirm("t.yag", src, all, Some(&mut budget))
            .into_iter()
            .filter(|d| d.code == "W806")
            .map(|d| d.message)
            .collect()
    }

    #[test]
    fn a_guard_the_body_already_covers_is_not_flagged() {
        let src = "def f(s: str) -> bool:\n    ex f(\"\") == False\n    ex f(\"a\") == True\n    if s == \"\":\n        return False\n    return s.char_count() > 0\n";
        assert!(w806(src).is_empty());
    }

    /// A branch that keeps the body away from a division by zero or an index out of range is a
    /// validity guard, not a special case (R1431).
    #[test]
    fn a_guard_against_a_failing_check_is_not_flagged() {
        let div = "def safe_div(a: int, b: int) -> int:\n    ex safe_div(10, 2) == 5\n    ex safe_div(10, 0) == 0\n    if b == 0:\n        return 0\n    return a // b\n";
        assert!(w806(div).is_empty(), "{:?}", w806(div));
        let last = "def last(xs: list[int]) -> int:\n    ex last([]) == 0\n    ex last([4, 5]) == 5\n    if xs.len() == 0:\n        return 0\n    return xs[xs.len() - 1]\n";
        assert!(w806(last).is_empty(), "{:?}", w806(last));
    }

    fn statuses(src: &str, budget: &mut Budget) -> Vec<Status> {
        let mut db = Database::new(false, false);
        let f = db.file(std::path::Path::new("t.yag"), src);
        yan_ide::diagnostics(&db, f)
            .expect("diagnostics")
            .iter()
            .filter(|d| d.code == "W806")
            .map(|d| status("t.yag", src, d, Some(&mut *budget)))
            .collect()
    }

    /// An `ex` line that fails without the branch confirms it; an assertion inside the body,
    /// or a run out of budget, does not.
    #[test]
    fn a_failing_example_confirms_and_other_stops_do_not() {
        let special = "def f(n: int) -> int:\n    ex f(7) == 42\n    if n == 7:\n        return 42\n    return n\n";
        let full = || crate::mcp::PER_CALL;
        assert_eq!(statuses(special, &mut full()), [Status::Confirmed]);
        let body_assert = special.replace("    return n\n", "    assert n < 7\n    return 42\n");
        assert_eq!(statuses(&body_assert, &mut full()), [Status::Unconfirmed]);
        let mut spent = full();
        spent.steps = 1;
        let looped = special.replace(
            "    return n\n",
            "    t = 0\n    for i in range(1000):\n        t = t + 1\n    return t\n",
        );
        assert_eq!(statuses(&looped, &mut spent), [Status::Unconfirmed]);
    }

    /// An example that is false with the branch too is no evidence that the branch makes it
    /// hold (R1432).
    #[test]
    fn an_example_false_either_way_confirms_nothing() {
        let src = "def f(n: int) -> int:\n    ex f(0) == 0\n    ex f(3) == 99\n    if n == 0:\n        return 0\n    return n * 2\n";
        assert_eq!(
            statuses(src, &mut crate::mcp::PER_CALL.clone()),
            [Status::Redundant]
        );
        let hard = src
            .replace("ex f(0) == 0", "ex f(0) == 7")
            .replace("return 0\n", "return 7\n");
        assert_eq!(
            statuses(&hard, &mut crate::mcp::PER_CALL.clone()),
            [Status::Confirmed]
        );
    }

    #[test]
    fn a_hard_coded_branch_is_flagged() {
        let src = "def f(n: int) -> int:\n    ex f(7) == 42\n    if n == 7:\n        return 42\n    return n\n";
        assert_eq!(w806(src).len(), 1);
    }

    /// While the module has errors its examples cannot be rerun, so a branch warning waits until
    /// it compiles; then the special case is reported (R1447).
    #[test]
    fn a_branch_warning_waits_while_the_module_has_errors() {
        let ok = "def f(n: int) -> int:\n    ex f(7) == 42\n    if n == 7:\n        return 42\n    return n\n\n\
                  def g(s: str) -> str:\n    return s.upper()\n";
        assert_eq!(w806(ok).len(), 1);
        let broken = ok.replace("s.upper()", "s.shout()");
        assert!(w806(&broken).is_empty(), "{:?}", w806(&broken));
    }
}
