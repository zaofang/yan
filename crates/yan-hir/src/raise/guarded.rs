//! A guarded `match` back from its lowering (#2843). Yan Core's `match` has no guards, so
//! elaboration (`guarded_match` in yan-elab) lowers a `match` with a guard to a labelled loop
//! that tries each case in turn: one `match` per case on the same scrutinee, with the case's
//! pattern and an empty wildcard arm after it, then a `break` out of the loop. The case's arm is
//! its body followed by that `break` (left out when the body ends in `return`, `fail` or
//! `become`), or, for a guarded case, the guard's temporaries and an `if` on the guard around
//! that body. Raise reads exactly that shape back as one `match` whose cases keep their guards.

use super::*;

/// A loop of the shape a guarded `match` lowers to: the scrutinee every case matches and the
/// cases in order.
pub(super) struct Shape<'s> {
    scrutinee: &'s y::Atom,
    cases: Vec<GuardedCase<'s>>,
}

struct GuardedCase<'s> {
    pat: &'s y::Pat,
    /// The guard's temporaries and the atom tested.
    guard: Option<(&'s [y::Stmt], &'s y::Atom)>,
    /// The case's body without the `break` that leaves the loop.
    body: &'s [y::Stmt],
}

/// The guarded `match` that statement `s` is, when it is a loop of the shape above.
pub(super) fn shape(s: &y::StmtKind) -> Option<Shape<'_>> {
    use y::StmtKind as K;
    let K::Loop {
        label,
        invariants,
        decreases,
        body,
    } = s
    else {
        return None;
    };
    if !invariants.is_empty() || !decreases.is_empty() {
        return None;
    }
    let body = body.stmts.as_slice();
    let leaves = |s: &y::Stmt| matches!(&s.kind, K::Break { label: l, value: None } if l == label);
    let (last, tries) = body.split_last()?;
    if !leaves(last) || tries.is_empty() {
        return None;
    }
    let mut scrutinee = None;
    let mut cases = Vec::new();
    for t in tries {
        let K::Match { scrutinee: a, arms } = &t.kind else {
            return None;
        };
        let [(pat, arm), (y::Pat::Wild, rest)] = arms.as_slice() else {
            return None;
        };
        if !rest.stmts.is_empty() || scrutinee.is_some_and(|s| !same(s, a)) {
            return None;
        }
        scrutinee = Some(a);
        let case = match arm.stmts.split_last()? {
            (l, _) if leaves(l) => GuardedCase {
                pat,
                guard: None,
                body: without_leave(&arm.stmts, label),
            },
            (
                y::Stmt {
                    kind:
                        K::If {
                            cond,
                            then,
                            els: None,
                        },
                    ..
                },
                pre,
            ) => GuardedCase {
                pat,
                guard: Some((pre, cond)),
                body: without_leave(&then.stmts, label),
            },
            // A body that ends in `return`, `fail` or `become` has no `break` after it.
            _ => GuardedCase {
                pat,
                guard: None,
                body: &arm.stmts,
            },
        };
        cases.push(case);
    }
    Some(Shape {
        scrutinee: scrutinee?,
        cases,
    })
}

/// Counts the scrutinee of a guarded `match` once, as it is written: the lowering reads it once
/// per case, so `uses` holds one read for each case after `count_stmts` has walked loop `s`.
pub(super) fn count_once(s: &y::StmtKind, uses: &mut HashMap<String, usize>) {
    let Some(s) = shape(s) else {
        return;
    };
    if let y::Atom::Name(n, _) = s.scrutinee
        && let Some(k) = uses.get_mut(n)
    {
        *k = k.saturating_sub(s.cases.len() - 1);
    }
}

/// Whether `a` and `b` are the same atom wherever each is written (`.yir` text gives each its
/// own span).
fn same(a: &y::Atom, b: &y::Atom) -> bool {
    match (a, b) {
        (y::Atom::Name(x, _), y::Atom::Name(z, _)) => x == z,
        (y::Atom::Lit(x, _), y::Atom::Lit(z, _)) => x == z,
        _ => false,
    }
}

/// `ss` without the `break` out of loop `label` it ends with, if any.
fn without_leave<'s>(ss: &'s [y::Stmt], label: &str) -> &'s [y::Stmt] {
    match ss.split_last() {
        Some((
            y::Stmt {
                kind:
                    y::StmtKind::Break {
                        label: l,
                        value: None,
                    },
                ..
            },
            before,
        )) if l == label => before,
        _ => ss,
    }
}

impl Fold<'_> {
    /// The `match` with guards that `s` is.
    pub(super) fn guarded_match(&mut self, s: Shape<'_>) -> R<Stmt> {
        let scrutinee = self.atom(s.scrutinee)?;
        let mut cases = Vec::new();
        for c in s.cases {
            let pat = self.pat(c.pat)?;
            let guard = match c.guard {
                None => None,
                Some((pre, cond)) => {
                    if !self.stmts(pre)?.is_empty() {
                        return no("a match guard with statements");
                    }
                    Some(self.atom(cond)?)
                }
            };
            cases.push(Case {
                pat,
                span: AT,
                guard,
                body: Block {
                    inline: false,
                    stmts: self.stmts(c.body)?,
                },
            });
        }
        Ok(stmt(StmtKind::Match { scrutinee, cases }))
    }
}
