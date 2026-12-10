//! W806 on a branch is kept only when the branch is the example's only source of its result
//! (RFC 0091 D1): the `ex` lines of the function are rerun with the condition replaced by
//! `False`, and a warning whose examples still hold is dropped. Anything that cannot be
//! rerun keeps the warning.

use yan_db::{Database, Loaded};
use yan_diag::Diagnostic;
use yan_interp::{Limits, Stop};

use crate::mcp::Budget;
use std::time::Instant;

use crate::examples::{self, Kind};

const BRANCH: &str = "this branch special-cases an `ex` input";

/// What rerunning a W806 warning's `ex` lines shows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// The examples still hold without the branch: the warning is dropped.
    Redundant,
    /// The warning stands: the examples stop holding without the branch, or it is not a branch
    /// warning (lookups keep the static rule, R1096).
    Confirmed,
    /// Nothing was rerun (no budget, an untrusted root, or a variant that does not load): the
    /// warning is kept, but it is no evidence that the special case is real.
    Unconfirmed,
}

/// `diags` without the W806 warnings on `if` conditions that the rest of the body makes redundant.
pub fn confirm(
    file: &str,
    src: &str,
    diags: Vec<Diagnostic>,
    mut budget: Option<&mut Budget>,
) -> Vec<Diagnostic> {
    diags
        .into_iter()
        .filter(|d| status(file, src, d, budget.as_deref_mut()) != Status::Redundant)
        .collect()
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
    for x in mine {
        let mut steps = 0;
        if budget.steps == 0 || budget.wall.is_zero() {
            return Status::Unconfirmed;
        }
        let start = Instant::now();
        let r = yan_interp::test_metered(
            m,
            &x.name,
            budget.limits(Limits::default()),
            &mut std::io::sink(),
            &mut steps,
        );
        budget.spend(steps, start.elapsed());
        match r {
            Ok(true) => {}
            // An example that fails without the branch confirms the warning: a false `ex` line
            // stops at the appended function's own `assert`.
            Ok(false) => return Status::Confirmed,
            Err(Stop::Panic(p))
                if x.panics.is_none()
                    && p.kind == "assert"
                    && p.trace.first().is_some_and(|f| f.item == x.name) =>
            {
                return Status::Confirmed;
            }
            // Any other stop (budget, unsupported, a panic in the body) is no result either way.
            Err(_) => return Status::Unconfirmed,
        }
    }
    Status::Redundant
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

    #[test]
    fn a_hard_coded_branch_is_flagged() {
        let src = "def f(n: int) -> int:\n    ex f(7) == 42\n    if n == 7:\n        return 42\n    return n\n";
        assert_eq!(w806(src).len(), 1);
    }
}
