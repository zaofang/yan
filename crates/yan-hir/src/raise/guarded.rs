//! A guarded `match` back from its lowering (#2843). Yan Core's `match` has no guards, so
//! elaboration (`guarded_match` in yan-elab) lowers a `match` with a guard to a labelled loop
//! that tries each case in turn: one `match` per case on the same scrutinee, with the case's
//! pattern and an empty wildcard arm after it, then a `break` out of the loop, or `unreachable`
//! where the match is exhaustive (RFC 0220 D3). The case's arm is
//! its body followed by that `break` (left out when the body ends in `return`, `fail` or
//! `become`), or, for a guarded case, the guard's temporaries and an `if` on the guard around
//! that body. A case whose pattern moves out of the scrutinee matches a copy of it that
//! elaboration inserts before that case's `match` (R565). Raise reads exactly that shape back as
//! one `match` whose cases keep their guards.

use super::*;

/// A loop of the shape a guarded `match` lowers to: the scrutinee every case matches and the
/// cases in order.
pub(super) struct Shape<'s> {
    label: &'s str,
    scrutinee: Scrutinee<'s>,
    cases: Vec<GuardedCase<'s>>,
    /// The match of the unguarded cases' patterns after the cases, for Yan Core's coverage
    /// check (#3947): it reads the scrutinee once more and prints as nothing.
    covering: bool,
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
    /// The atom the case's own `match` reads: the scrutinee or the copy inserted for the case.
    matched: &'s y::Atom,
    guard: Option<Guard<'s>>,
    /// The case's body without the `break` that leaves the loop.
    body: &'s [y::Stmt],
}

/// A case's guard as elaboration computes it.
enum Guard<'s> {
    /// The guard's temporaries and the atom tested.
    Atom(&'s [y::Stmt], &'s y::Atom),
    /// A short-circuit `and` or `or` (#2855 item 2): the left operand's temporaries, the join
    /// point `k` with `params`, whose body is the `if` on its parameter, and the `if` that jumps
    /// to it (R1369).
    Joined {
        pre: &'s [y::Stmt],
        k: &'s str,
        params: &'s [y::Param],
        next: &'s y::StmtKind,
    },
}

impl<'s> Guard<'s> {
    /// The statements before the guard's test, where a `case P as n` binds `n` first.
    fn pre(&self) -> &'s [y::Stmt] {
        match self {
            Guard::Atom(pre, _) | Guard::Joined { pre, .. } => pre,
        }
    }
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
    // An exhaustive match ends with `unreachable`, which no value reaches (RFC 0220 D3).
    if !(leaves(last) || matches!(last.kind, K::Unreachable)) || tries.is_empty() {
        return None;
    }
    // The coverage match: every arm empty and none a wildcard, which a case's `match` has.
    let mut covering = None;
    if let [
        rest @ ..,
        y::Stmt {
            kind: K::Match { scrutinee: a, arms },
            ..
        },
    ] = tries
        && (arms.iter()).all(|(p, b)| b.stmts.is_empty() && !matches!(p, y::Pat::Wild))
        && !rest.is_empty()
    {
        covering = Some(Scrutinee::Atom(a));
        tries = rest;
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
        let K::Match {
            arms,
            scrutinee: matched,
        } = &t.kind
        else {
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
                matched,
                guard: None,
                body: without_leave(&arm.stmts, label),
            },
            (next, [pre @ .., jp]) if let Some((k, params, then)) = joined_guard(jp, next) => {
                GuardedCase {
                    pat,
                    matched,
                    guard: Some(Guard::Joined {
                        pre,
                        k,
                        params,
                        next: &next.kind,
                    }),
                    body: without_leave(&then.stmts, label),
                }
            }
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
                matched,
                guard: Some(Guard::Atom(pre, cond)),
                body: without_leave(&then.stmts, label),
            },
            // A body that ends in `return`, `fail` or `become` has no `break` after it.
            _ => GuardedCase {
                pat,
                matched,
                guard: None,
                body: &arm.stmts,
            },
        };
        cases.push(case);
    }
    let scrutinee = scrutinee?;
    if covering.is_some_and(|c| !scrutinee.same(c)) {
        return None;
    }
    Some(Shape {
        label,
        scrutinee,
        cases,
        covering: covering.is_some(),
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
        *k = k.saturating_sub(s.cases.len() - 1 + usize::from(s.covering));
    }
}

/// The join point of a guard that is a short-circuit `and` or `or` (R1369), when `jp` and `next`
/// end a case's arm: its name, its parameters and the guard's `if` on its parameter, the join
/// point's whole body.
fn joined_guard<'s>(
    jp: &'s y::Stmt,
    next: &'s y::Stmt,
) -> Option<(&'s str, &'s [y::Param], &'s y::Block)> {
    let y::StmtKind::Jp { name, params, body } = &jp.kind else {
        return None;
    };
    let [y::Param::Value { name: v, .. }] = params.as_slice() else {
        return None;
    };
    let [
        y::Stmt {
            kind:
                y::StmtKind::If {
                    cond: y::Atom::Name(c, _),
                    then,
                    els: None,
                },
            ..
        },
    ] = body.stmts.as_slice()
    else {
        return None;
    };
    (c == v && short_circuit::shape(name, &next.kind).is_some()).then_some((
        name.as_str(),
        params.as_slice(),
        then,
    ))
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
        self.leaving.push(s.label.to_owned());
        let cases = self.guarded_cases(s.cases);
        self.leaving.pop();
        Ok(stmt(StmtKind::Match {
            scrutinee,
            cases: cases?,
        }))
    }

    /// How many cases of guarded `match` `s` on temporary `n` start with the binding of a
    /// capture `as` (see [`Fold::capture_reads`]).
    pub(super) fn guarded_capture_reads(&self, n: &str, s: &Shape<'_>) -> usize {
        if !matches!(s.scrutinee, Scrutinee::Atom(y::Atom::Name(x, _)) if x == n) {
            return 0;
        }
        s.cases
            .iter()
            .filter(|c| {
                let head = c.guard.as_ref().map_or(c.body, Guard::pre);
                self.captures(c.pat, c.matched, head, c.guard.is_some())
            })
            .count()
    }

    fn guarded_cases(&mut self, cs: Vec<GuardedCase<'_>>) -> R<Vec<Case>> {
        let mut cases = Vec::new();
        for c in cs {
            // A `case P as n` binds `n` first, before the guard's temporaries (R1370).
            let head = c.guard.as_ref().map_or(c.body, Guard::pre);
            let (pat, rest) = self.arm_pat(c.matched, c.pat, head, c.guard.is_some())?;
            let body = if c.guard.is_some() { c.body } else { rest };
            let guard = match c.guard {
                None => None,
                Some(g) => {
                    if !self.stmts(rest)?.is_empty() {
                        return no("a match guard with statements");
                    }
                    Some(match g {
                        Guard::Atom(_, cond) => self.atom(cond)?,
                        Guard::Joined {
                            k, params, next, ..
                        } => {
                            let Some(x) = self.short_circuit(k, params, next)? else {
                                unreachable!("shape checked")
                            };
                            x
                        }
                    })
                }
            };
            cases.push(Case {
                pat,
                span: AT,
                guard,
                body: Block {
                    inline: false,
                    stmts: self.stmts(body)?,
                }
                .into(),
            });
        }
        Ok(cases)
    }
}
