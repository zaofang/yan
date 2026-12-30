use yan_hir as j;

pub(crate) fn walk<'e>(e: &'e j::Expr, f: &mut impl FnMut(&'e j::Expr)) {
    walk_scoped(e, &mut Vec::new(), &mut |x, _| f(x));
}

/// Each name a lambda's `body` reads from outside it, with the expression that reads it: not
/// one of `params`, a comprehension target or a nested lambda's parameter in scope there. The
/// one scan of a lambda's captures, so the escape checks, the loans and the lowered captures
/// agree (#3482).
pub(crate) fn free_names<'e>(
    params: &[String],
    body: &'e j::Expr,
    f: &mut impl FnMut(&'e str, &'e j::Expr),
) {
    walk_scoped(body, &mut Vec::new(), &mut |x, bound| {
        if let j::ExprKind::Name(n) = &x.kind
            && !params.contains(n)
            && !bound.contains(&n.as_str())
        {
            f(n, x);
        }
    });
}

/// Every subexpression of `e`, `e` first, with the names an enclosing comprehension or lambda
/// inside `e` binds at that point.
pub(crate) fn walk_scoped<'e>(
    e: &'e j::Expr,
    bound: &mut Vec<&'e str>,
    f: &mut impl FnMut(&'e j::Expr, &[&'e str]),
) {
    f(e, bound);
    use j::ExprKind as K;
    match &e.kind {
        K::Tuple(xs) | K::List(xs) | K::Set(xs) => xs.iter().for_each(|x| walk_scoped(x, bound, f)),
        K::Dict(kvs) => kvs.iter().for_each(|(k, v)| {
            walk_scoped(k, bound, f);
            walk_scoped(v, bound, f);
        }),
        K::Comp {
            elem,
            value,
            target,
            iter,
            cond,
            ..
        } => {
            let n = bound.len();
            bound.extend(target.iter().map(String::as_str));
            walk_scoped(elem, bound, f);
            value.iter().for_each(|v| walk_scoped(v, bound, f));
            bound.truncate(n);
            walk_scoped(iter, bound, f);
            bound.extend(target.iter().map(String::as_str));
            cond.iter().for_each(|c| walk_scoped(c, bound, f));
            bound.truncate(n);
        }
        K::Attr(b, ..)
        | K::Reflect(b, _)
        | K::Try(b)
        | K::Unary(_, b)
        | K::Not(b)
        | K::Reify(b)
        | K::Stage(b)
        | K::Cast(b, _) => walk_scoped(b, bound, f),
        K::Lambda(params, b) => {
            let n = bound.len();
            bound.extend(params.iter().map(String::as_str));
            walk_scoped(b, bound, f);
            bound.truncate(n);
        }
        K::Call(c, args) => {
            walk_scoped(c, bound, f);
            for a in args {
                match &a.kind {
                    j::ArgKind::Expr(x) | j::ArgKind::Ref(x) | j::ArgKind::Become(x) => {
                        walk_scoped(x, bound, f)
                    }
                }
            }
        }
        K::Index(a, b) | K::Binary(_, a, b) | K::Compare(_, a, b) => {
            walk_scoped(a, bound, f);
            walk_scoped(b, bound, f);
        }
        K::Slice(a, parts, _) => {
            walk_scoped(a, bound, f);
            parts
                .iter()
                .flatten()
                .for_each(|p| walk_scoped(p, bound, f));
        }
        K::Cond { then, cond, els } => {
            walk_scoped(then, bound, f);
            walk_scoped(cond, bound, f);
            walk_scoped(els, bound, f);
        }
        K::Fallback(a, fb) => {
            walk_scoped(a, bound, f);
            match &**fb {
                j::Fallback::Value(x) | j::Fallback::Fail(x) => walk_scoped(x, bound, f),
                j::Fallback::Bind(n, x) => {
                    bound.push(n);
                    walk_scoped(x, bound, f);
                    bound.pop();
                }
                j::Fallback::Return(x) => x.iter().for_each(|x| walk_scoped(x, bound, f)),
                j::Fallback::Break | j::Fallback::Continue | j::Fallback::Block(..) => {}
            }
        }
        K::FStr { pieces, .. } => {
            for p in pieces {
                if let j::FPiece::Expr(x, _) = p {
                    walk_scoped(x, bound, f);
                }
            }
        }
        K::Name(_) | K::Lit(_) | K::Hole | K::Wild => {}
    }
}

/// Each expression of the statements `stmts`, the blocks nested in them included, with the
/// names bound where it is read: `params`, and what an earlier statement of an enclosing block
/// binds by `let`, a loop target, a case or `select` pattern, a `with` binding or a fallback's
/// binder. What [`free_names`] reads for a closure whose body is statements, a streaming `par
/// for` body (RFC 0145 D4), so it stays the one scan of a closure's captures (#3482).
pub(crate) fn scoped_exprs<'e>(
    params: &[String],
    stmts: &'e [j::Stmt],
) -> Vec<(Vec<String>, &'e j::Expr)> {
    let mut out = Vec::new();
    scoped_stmts(&mut params.to_vec(), stmts, &mut out);
    out
}

fn scoped_stmts<'e>(
    bound: &mut Vec<String>,
    stmts: &'e [j::Stmt],
    out: &mut Vec<(Vec<String>, &'e j::Expr)>,
) {
    use j::StmtKind as K;
    let n = bound.len();
    for s in stmts {
        let exprs = super::stmt_exprs(s);
        for e in &exprs {
            out.push((bound.clone(), e));
            walk(e, &mut |x| {
                if let j::ExprKind::Fallback(_, fb) = &x.kind
                    && let j::Fallback::Block(binder, b) = &**fb
                {
                    let m = bound.len();
                    bound.extend(binder.iter().cloned());
                    scoped_stmts(bound, b, out);
                    bound.truncate(m);
                }
            });
        }
        let mut nested = |names: Vec<String>, b: &'e [j::Stmt], bound: &mut Vec<String>| {
            let m = bound.len();
            bound.extend(names);
            scoped_stmts(bound, b, out);
            bound.truncate(m);
        };
        match &s.kind {
            K::For { target, body, .. }
            | K::Par {
                body: j::ParBody::For { target, body, .. },
                ..
            } => nested(target.clone(), body, bound),
            K::StageFor { target, body, .. } => nested(vec![target.clone()], body, bound),
            K::With {
                kind: j::WithKind::Bind(name, _),
                body,
            } => nested(vec![name.clone()], &body.stmts, bound),
            K::Match { cases, .. } => {
                for c in cases {
                    nested(crate::bounds::pat_names(&c.pat), &c.body.stmts, bound);
                }
            }
            K::Select(arms) => {
                for a in arms {
                    let names = a.pat.as_ref().map(crate::bounds::pat_names);
                    nested(names.unwrap_or_default(), &a.body.stmts, bound);
                }
            }
            _ => {
                for b in super::blocks::own_blocks(s) {
                    nested(Vec::new(), b, bound);
                }
            }
        }
        if let K::Bind { target, .. } | K::Ghost { name: target, .. } = &s.kind {
            bound.push(target.clone());
        }
    }
    bound.truncate(n);
}
