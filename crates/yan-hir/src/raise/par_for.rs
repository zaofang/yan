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

impl Fold<'_> {
    /// `par for x in xs: body` for a `par` closure bound by `ss[0]` that the next statement
    /// passes to `std.sched.par_each` (or its `concurrent` form) as the body of a streaming
    /// `par for` (RFC 0145 D4): the closure's `ret ()` before its end is the `continue` that
    /// ended its item, a `limit` of 0 was not written, and an iterable that is not an iterator
    /// is pulled from the list it was collected into. Returns how many statements it consumed,
    /// or `None` for any other statement.
    pub(super) fn par_each(&mut self, ss: &[y::Stmt], out: &mut Vec<Stmt>) -> R<Option<usize>> {
        use y::StmtKind as K;
        let [first, second, ..] = ss else {
            return Ok(None);
        };
        let (
            K::Let {
                pat: y::Pat::Bind(f),
                rhs: y::Rhs::Closure(c),
                ..
            },
            K::Rhs(y::Rhs::Call(call)),
        ) = (&first.kind, &second.kind)
        else {
            return Ok(None);
        };
        let p = call.path.join(".");
        let Some(k) = yan_core::std_call::PAR_EACH.iter().position(|e| *e == p) else {
            return Ok(None);
        };
        let vals = self.values(call);
        let [it, limit, y::Atom::Name(g, _)] = vals.as_slice() else {
            return Ok(None);
        };
        let [
            y::Param::Value {
                name: param, ty: t, ..
            },
        ] = c.params.as_slice()
        else {
            return Ok(None);
        };
        if g != f || !generated(f) || c.once {
            return Ok(None);
        }
        self.types.insert(param.clone(), t.clone());
        count_stmts(&c.body.stmts, &mut self.uses);
        // A tuple target binds each name to a field of the generated parameter first.
        let names = fields(param, &c.body.stmts);
        let (target, stmts) = match names.len() {
            0 | 1 => (vec![param.clone()], &c.body.stmts[..]),
            n => (names, &c.body.stmts[n..]),
        };
        let mut body = self.stmts(stmts)?;
        if matches!(body.last().map(|s| &s.kind), Some(k) if ended(k)) {
            body.pop();
        }
        continued(&mut body);
        let iter = self.atom(it)?;
        let iter = uncollected(iter);
        let limit = match limit {
            y::Atom::Lit(y::Literal::Int(n), _) if n == "0" => None,
            l => Some(self.atom(l)?),
        };
        out.push(stmt(StmtKind::Par {
            concurrent: k == 1,
            limit,
            body: ParBody::For {
                target,
                iter,
                contracts: Vec::new(),
                body,
            },
        }));
        Ok(Some(2))
    }
}

/// The names the leading statements of `ss` bind to the fields `_0`, `_1`, ... of the generated
/// parameter `p`, in order: a tuple target's.
fn fields(p: &str, ss: &[y::Stmt]) -> Vec<String> {
    if !generated(p) {
        return Vec::new();
    }
    let field = |(i, s): (usize, &y::Stmt)| match &s.kind {
        y::StmtKind::Let {
            pat: y::Pat::Bind(n),
            rhs: y::Rhs::Proj(q) | y::Rhs::Copy(q),
            ..
        } if q.root == p
            && matches!(q.projs.as_slice(), [y::Proj::Field(f, _)] if *f == format!("_{i}")) =>
        {
            Some(n.clone())
        }
        _ => None,
    };
    ss.iter().enumerate().map_while(field).collect()
}

/// A statement that returns unit: the end of a streaming `par for` item.
fn ended(k: &StmtKind) -> bool {
    matches!(k, StmtKind::Return(None))
        || matches!(k, StmtKind::Return(Some(x)) if matches!(x.kind, ExprKind::Lit(Lit::None)))
}

/// Each `return` of unit in `ss`, outside the closures and loops in it, as the `continue` that
/// ended the item there.
fn continued(ss: &mut [Stmt]) {
    for s in ss {
        if ended(&s.kind) {
            s.kind = StmtKind::Continue;
            continue;
        }
        match &mut s.kind {
            StmtKind::If { arms, els } => {
                arms.iter_mut().for_each(|(_, b)| continued(&mut b.stmts));
                els.iter_mut().for_each(|b| continued(&mut b.stmts));
            }
            StmtKind::Match { cases, .. } => {
                for c in cases {
                    continued(&mut std::sync::Arc::make_mut(&mut c.body).stmts);
                }
            }
            StmtKind::With { body, .. } => continued(&mut body.stmts),
            StmtKind::Unsafe(b) => continued(b),
            _ => {}
        }
    }
}

/// The iterable `xs` for `[x for x in xs]`, the list elaboration collected a range or a
/// collection into, which a `par for` iterates in the same order.
fn uncollected(x: Expr) -> Expr {
    match x.kind {
        ExprKind::Comp {
            kind: CompKind::List,
            par: None,
            elem,
            value: None,
            target,
            iter,
            cond: None,
        } if matches!((&elem.kind, target.as_slice()), (ExprKind::Name(n), [t]) if n == t) => *iter,
        kind => Expr { kind, ..x },
    }
}
