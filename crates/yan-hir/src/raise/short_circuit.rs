//! A short-circuit `and` or `or` back from its join point (#2854). Yan Core has no
//! short-circuit operator, so elaboration (`K::Binary("and" | "or")` in yan-elab's
//! `lower/rhs.rs`) lowers `x and y` to a join point `k` with one `bool` parameter, whose body is
//! the rest of the block, followed by an `if` on `x`: its `then` arm computes `y` and jumps to
//! `k` with it, its `else` arm jumps to `k` with `false`. `x or y` is the mirror: `then` jumps
//! with `true`, `else` computes `y`. Raise reads exactly that shape back as the operator.

use super::*;

/// The operator, the left operand and the arm computing the right operand, when `next`, after
/// join point `k`, is the `if` of a short-circuit `and` or `or`.
pub(super) fn shape<'s>(
    k: &str,
    next: &'s y::StmtKind,
) -> Option<(&'static str, &'s y::Atom, &'s y::Block)> {
    let y::StmtKind::If {
        cond,
        then,
        els: Some(els),
    } = next
    else {
        return None;
    };
    let (op, rest) = match (short(k, then), short(k, els)) {
        (None, Some(false)) => ("and", then),
        (Some(true), None) => ("or", els),
        _ => return None,
    };
    ends_in_jump(k, &rest.stmts).then_some((op, cond, rest))
}

/// The one statement of an arm that jumps to `k` with a literal: the operand an `and` (`false`)
/// or an `or` (`true`) gives when its left operand decides.
fn short(k: &str, b: &y::Block) -> Option<bool> {
    match b.stmts.as_slice() {
        [
            y::Stmt {
                kind: y::StmtKind::Jump { name, args },
                ..
            },
        ] if name == k => match args.as_slice() {
            [y::Atom::Lit(y::Literal::Bool(v), _)] => Some(*v),
            _ => None,
        },
        _ => None,
    }
}

impl Fold<'_> {
    /// `x and y` or `x or y`, when join point `k` with `params` is followed by statement `next`
    /// of the shape above. The join point's parameter takes the operator's place, so it must be
    /// read once.
    pub(super) fn short_circuit(
        &mut self,
        k: &str,
        params: &[y::Param],
        next: &y::StmtKind,
    ) -> R<Option<Expr>> {
        let Some((op, cond, rest)) = shape(k, next) else {
            return Ok(None);
        };
        match params {
            [y::Param::Value { name: v, .. }] if self.uses(v) == 1 => {}
            _ => return no("an `and` or `or` whose value is read other than once"),
        }
        let x = self.atom(cond)?;
        let y = self.jumped(k, &rest.stmts)?;
        Ok(Some(e(ExprKind::Binary(op, Box::new(x), Box::new(y)))))
    }

    /// `while x and y` (or `or`): a loop body whose test is a short-circuit join, as
    /// elaboration expands it: the left operand's temporaries, the join point, whose body is
    /// `if v {} else { break }` followed by the loop's body, and the `if` that jumps to it. A
    /// left operand that is itself a short-circuit nests the outer join in the inner join
    /// point's body. Returns the condition and the loop's body.
    pub(super) fn loop_test<'s>(
        &mut self,
        label: &str,
        ss: &'s [y::Stmt],
    ) -> R<Option<(Expr, &'s [y::Stmt])>> {
        let j = lets(ss);
        if !matches!(ss.get(j).map(|s| &s.kind), Some(y::StmtKind::Jp { .. }))
            || !loop_shape(label, ss)
        {
            return Ok(None);
        }
        self.loop_cond(ss).map(Some)
    }

    /// The test and body of a loop body of [`loop_shape`].
    fn loop_cond<'s>(&mut self, ss: &'s [y::Stmt]) -> R<(Expr, &'s [y::Stmt])> {
        use y::StmtKind as K;
        let j = lets(ss);
        if !self.stmts(&ss[..j])?.is_empty() {
            return no("a loop condition with statements");
        }
        match &ss[j..] {
            [
                y::Stmt {
                    kind: K::If { cond, .. },
                    ..
                },
                rest @ ..,
            ] => Ok((self.atom(cond)?, rest)),
            [
                y::Stmt {
                    kind: K::Jp { name, params, body },
                    ..
                },
                next,
            ] => {
                let Some(x) = self.short_circuit(name, params, &next.kind)? else {
                    unreachable!("shape checked")
                };
                let [y::Param::Value { name: v, ty: t, .. }] = params.as_slice() else {
                    unreachable!("shape checked")
                };
                self.types.insert(v.clone(), t.clone());
                self.bind_pending(v, Pending::Expr(x));
                self.loop_cond(&body.stmts)
            }
            _ => unreachable!("shape checked"),
        }
    }

    /// The value statements `ss` pass to join point `k`: the argument of the jump they end in,
    /// with the temporaries computing it folded in. A right operand that is itself a join (a
    /// nested `and`, `or` or `x else v`) ends in that join point, whose body jumps on to `k`.
    fn jumped(&mut self, k: &str, ss: &[y::Stmt]) -> R<Expr> {
        use y::StmtKind as K;
        match ss {
            [
                pre @ ..,
                y::Stmt {
                    kind: K::Jump { name, args },
                    ..
                },
            ] if name == k => {
                let [v] = args.as_slice() else {
                    return no("a jump with other than one argument");
                };
                if !self.stmts(pre)?.is_empty() {
                    return no("an `and` or `or` operand with statements");
                }
                self.atom(v)
            }
            [
                pre @ ..,
                y::Stmt {
                    kind:
                        K::Jp {
                            name: inner,
                            params,
                            body,
                        },
                    ..
                },
                next,
            ] => {
                let [y::Param::Value { name: v, ty: t, .. }] = params.as_slice() else {
                    return no("a join point with other than one parameter");
                };
                if !self.stmts(pre)?.is_empty() {
                    return no("an `and` or `or` operand with statements");
                }
                let x = match self.short_circuit(inner, params, &next.kind)? {
                    Some(x) => x,
                    None => match self.fallback(inner, &next.kind)? {
                        Some(x) => x,
                        None => return no("join points"),
                    },
                };
                self.types.insert(v.clone(), t.clone());
                self.bind_pending(v, Pending::Expr(x));
                self.jumped(k, &body.stmts)
            }
            _ => no("an `and` or `or` operand with statements"),
        }
    }
}

/// How many generated temporaries `ss` starts with.
fn lets(ss: &[y::Stmt]) -> usize {
    ss.iter()
        .take_while(
            |s| matches!(&s.kind, y::StmtKind::Let { pat: y::Pat::Bind(n), .. } if generated(n)),
        )
        .count()
}

/// Whether loop body `ss` of loop `label` is a `while` test of short-circuit joins: after
/// temporaries, either `if c {} else { break }` or a join point of one parameter followed by
/// its `if` (see [`shape`]), whose body is again of this shape.
fn loop_shape(label: &str, ss: &[y::Stmt]) -> bool {
    use y::StmtKind as K;
    match &ss[lets(ss)..] {
        [
            y::Stmt {
                kind: K::If {
                    then, els: Some(b), ..
                },
                ..
            },
            ..,
        ] => {
            then.stmts.is_empty()
                && matches!(b.stmts.as_slice(),
                    [y::Stmt { kind: K::Break { label: l, value: None }, .. }] if l == label)
        }
        [
            y::Stmt {
                kind: K::Jp { name, params, body },
                ..
            },
            next,
        ] => {
            matches!(params.as_slice(), [y::Param::Value { .. }])
                && shape(name, &next.kind).is_some()
                && loop_shape(label, &body.stmts)
        }
        _ => false,
    }
}

/// Whether `ss` ends in a jump to `k`, directly or through the join points of a nested join.
fn ends_in_jump(k: &str, ss: &[y::Stmt]) -> bool {
    match ss {
        [
            ..,
            y::Stmt {
                kind: y::StmtKind::Jump { name, .. },
                ..
            },
        ] => name == k,
        [
            ..,
            y::Stmt {
                kind: y::StmtKind::Jp { body, .. },
                ..
            },
            _,
        ] => ends_in_jump(k, &body.stmts),
        _ => false,
    }
}
