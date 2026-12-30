//! A `par` comprehension, which yan-elab lowers to a call on the `sched` handler whose closure
//! argument is the body (RFC 0145 D3, `yan_core::std_call::PAR_FOR`), raised back to the
//! comprehension. With a condition the body returns `Some(e)` or `None` and the `None`s are
//! dropped (`PAR_FOR_KEEP`): its closure is raised as `lambda x: e if c else None`, which only this
//! module reads.

use super::*;

impl Fold<'_> {
    /// `par [e for x in xs]` for a call of `std.sched.par_map` (or its `concurrent` form) on
    /// `xs` and a one-parameter closure, and `par [e for x in xs if c]` for `std.sched.drop_none`
    /// of one whose closure returns `e` under `c`. `None` for any other call.
    pub(super) fn par_for(&mut self, c: &y::Call) -> R<Option<Expr>> {
        let p = c.path.join(".");
        let vals = self.values(c);
        if p == yan_core::std_call::PAR_FOR_KEEP
            && let [ys] = vals.as_slice()
            && let Some(Expr {
                kind: ExprKind::Comp { cond: Some(_), .. },
                ..
            }) = self.peek(ys)
        {
            return self.atom(ys).map(Some);
        }
        let Some(k) = yan_core::std_call::PAR_FOR.iter().position(|f| *f == p) else {
            return Ok(None);
        };
        let [xs, f] = vals.as_slice() else {
            return Ok(None);
        };
        let Some(Expr {
            kind: ExprKind::Lambda(params, _),
            ..
        }) = self.peek(f)
        else {
            return Ok(None);
        };
        if params.len() != 1 {
            return Ok(None);
        }
        let iter = self.atom(xs)?;
        let ExprKind::Lambda(target, body) = self.atom(f)?.kind else {
            unreachable!("peeked a lambda")
        };
        let (elem, cond) = match body.kind {
            ExprKind::Cond { then, cond, els } if matches!(els.kind, ExprKind::Lit(Lit::None)) => {
                (then, Some(cond))
            }
            _ => (body, None),
        };
        Ok(Some(e(ExprKind::Comp {
            kind: CompKind::List,
            par: Some(k == 1),
            elem,
            value: None,
            target,
            iter: Box::new(iter),
            cond,
        })))
    }
}

/// A closure with parameters `params` whose raised body `ss`, with `last` its last statement, is
/// more than one expression: `lambda x: e if c else None` for a `par` comprehension's body with a
/// condition, which returns `Some(e)` when `c` holds and `None` otherwise.
pub(super) fn other_closure(params: Vec<Name>, mut ss: Vec<Stmt>, last: Option<Stmt>) -> R<Expr> {
    ss.extend(last);
    match guarded_body(&ss) {
        Some(x) => Ok(eta::value(params, x)),
        None => no("a closure whose body is not one expression"),
    }
}

fn guarded_body(ss: &[Stmt]) -> Option<Expr> {
    let [
        Stmt {
            kind: StmtKind::If { arms, els: None },
            ..
        },
        Stmt {
            kind: StmtKind::Return(Some(none)),
            ..
        },
    ] = ss
    else {
        return None;
    };
    let [(cond, then)] = arms.as_slice() else {
        return None;
    };
    let [
        Stmt {
            kind: StmtKind::Return(Some(x)),
            ..
        },
    ] = then.stmts.as_slice()
    else {
        return None;
    };
    matches!(none.kind, ExprKind::Lit(Lit::None)).then(|| {
        e(ExprKind::Cond {
            then: Box::new(x.clone()),
            cond: Box::new(cond.clone()),
            els: Box::new(none.clone()),
        })
    })
}
