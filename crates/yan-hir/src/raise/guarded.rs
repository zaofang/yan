//! A guarded `match` back from its lowering (#2843). Yan Core's `match` has no guards, so
//! elaboration (`guarded_match` in yan-elab) lowers a `match` with a guard to a labelled loop
//! that tries each case in turn: one `match` per case on the same scrutinee, with the case's
//! pattern and an empty wildcard arm after it, then a `break` out of the loop. The case's arm is
//! its body followed by that `break` (left out when the body ends in `return`, `fail` or
//! `become`), or, for a guarded case, the guard's temporaries and an `if` on the guard around
//! that body. A case whose pattern moves out of the scrutinee matches a copy of it that
//! elaboration inserts before that case's `match` (R565). Raise reads exactly that shape back as
//! one `match` whose cases keep their guards.

use super::*;

/// A loop of the shape a guarded `match` lowers to: the scrutinee every case matches and the
/// cases in order.
pub(super) struct Shape<'s> {
    scrutinee: Scrutinee<'s>,
    cases: Vec<GuardedCase<'s>>,
}

/// The scrutinee as a case matches it: the atom itself, or a copy of the named local inserted
/// before the case's `match`.
#[derive(Clone, Copy)]
enum Scrutinee<'s> {
    Atom(&'s y::Atom),
    Copied(&'s y::Place),
}

impl Scrutinee<'_> {
    /// Whether two cases match the same value, wherever each is written (`.yir` text gives each
    /// atom its own span).
    fn same(self, other: Scrutinee<'_>) -> bool {
        let name = |s: Scrutinee<'_>| match s {
            Scrutinee::Atom(y::Atom::Name(n, _)) => Some(n.clone()),
            Scrutinee::Copied(p) => Some(p.root.clone()),
            Scrutinee::Atom(y::Atom::Lit(..)) => None,
        };
        match (self, other) {
            (Scrutinee::Atom(y::Atom::Lit(x, _)), Scrutinee::Atom(y::Atom::Lit(z, _))) => x == z,
            _ => name(self).is_some() && name(self) == name(other),
        }
    }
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
    let (last, mut tries) = body.split_last()?;
    if !leaves(last) || tries.is_empty() {
        return None;
    }
    let mut scrutinee: Option<Scrutinee<'_>> = None;
    let mut cases = Vec::new();
    while !tries.is_empty() {
        // A copy of the scrutinee elaboration inserted for this case, then the case's `match`.
        let (this, t) = match tries {
            [
                y::Stmt {
                    kind:
                        K::Let {
                            pat: y::Pat::Bind(c),
                            rhs: y::Rhs::Copy(from),
                            ..
                        },
                    ..
                },
                m @ y::Stmt {
                    kind:
                        K::Match {
                            scrutinee: y::Atom::Name(n, _),
                            ..
                        },
                    ..
                },
                ..,
            ] if generated(c) && n == c && from.projs.is_empty() => {
                tries = &tries[2..];
                (Scrutinee::Copied(from), m)
            }
            [
                m @ y::Stmt {
                    kind: K::Match { scrutinee: a, .. },
                    ..
                },
                ..,
            ] => {
                tries = &tries[1..];
                (Scrutinee::Atom(a), m)
            }
            _ => return None,
        };
        let K::Match { arms, .. } = &t.kind else {
            return None;
        };
        let [(pat, arm), (y::Pat::Wild, rest)] = arms.as_slice() else {
            return None;
        };
        if !rest.stmts.is_empty() || scrutinee.is_some_and(|s| !s.same(this)) {
            return None;
        }
        // The scrutinee prints as written: the atom where a case matches it directly.
        if !matches!(scrutinee, Some(Scrutinee::Atom(_))) {
            scrutinee = Some(this);
        }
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
/// per case, directly or through an inserted copy, so `uses` holds one read for each case after
/// `count_stmts` has walked loop `s`.
pub(super) fn count_once(s: &y::StmtKind, uses: &mut HashMap<String, usize>) {
    let Some(s) = shape(s) else {
        return;
    };
    let n = match s.scrutinee {
        Scrutinee::Atom(y::Atom::Name(n, _)) => n,
        Scrutinee::Copied(p) => &p.root,
        Scrutinee::Atom(y::Atom::Lit(..)) => return,
    };
    if let Some(k) = uses.get_mut(n) {
        *k = k.saturating_sub(s.cases.len() - 1);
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
        // The copies elaboration inserted before each case are left out (R565).
        let scrutinee = match s.scrutinee {
            Scrutinee::Atom(a) => self.atom(a)?,
            Scrutinee::Copied(p) => self.place(p)?,
        };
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
