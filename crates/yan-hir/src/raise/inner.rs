use super::*;

impl<'a> Fold<'a> {
    pub(super) fn stmt_inner(
        &mut self,
        ss: &[y::Stmt],
        out: &mut Vec<Stmt>,
        work: &mut lookahead::Lookahead,
    ) -> R<usize> {
        use y::StmtKind as K;
        let s = &ss[0];
        if let K::Let { rhs, .. } | K::Assign { rhs, .. } | K::Rhs(rhs) = &s.kind
            && let y::Rhs::Call(c) | y::Rhs::Try(c) | y::Rhs::Propagate { call: c, .. } = rhs
        {
            self.marks.consume(&self.marks.args(c));
        }
        match &s.kind {
            K::Let {
                pat: y::Pat::Bind(n),
                ty: t,
                rhs,
                mutable,
                ..
            } => {
                self.types.insert(n.clone(), t.clone());
                if *mutable
                    && generated(n)
                    && let Some(k) = self.for_loop(s, n, rhs, &ss[1..], out)?
                {
                    return Ok(1 + k);
                }
                if *mutable
                    && generated(n)
                    && let y::Rhs::Copy(from) = rhs
                    && let Some(k) = self.evolve(n, from, &ss[1..], out, work)?
                {
                    return Ok(1 + k);
                }
                if generated(n)
                    && let y::Rhs::Ctor(_) = rhs
                    && let Some((list, k)) = tuple_iterated(n, &ss[1..])
                {
                    let value = self.rhs(rhs)?;
                    self.bind_pending(&list, Pending::Expr(value));
                    return Ok(1 + k);
                }
                if generated(n) {
                    let (names, k) = destructured(n, &ss[1..]);
                    if !names.is_empty() && self.uses(n) == names.len() {
                        let mut value = self.rhs(rhs)?;
                        // `a, b = x, y` elaborates as a parallel assignment, not through a tuple.
                        if matches!(rhs, y::Rhs::Ctor(y::Ctor::Tuple(_))) {
                            out.push(stmt(StmtKind::Assign {
                                target: name(n),
                                ty: None,
                                value,
                            }));
                            value = name(n);
                        }
                        self.learn_types(&names, &ss[1 + names.len()..]);
                        out.push(stmt(StmtKind::Assign {
                            target: tuple_target(&names),
                            ty: None,
                            value,
                        }));
                        return Ok(1 + k);
                    }
                    let builder = match rhs {
                        y::Rhs::Call(c) if c.args.is_empty() => match c.path.join(".").as_str() {
                            "std.list.new" => Some(Pending::List(Vec::new())),
                            "std.set.new" => Some(Pending::Set(Vec::new())),
                            "std.dict.new" => Some(Pending::Dict(Vec::new())),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(b) = builder
                        && self.uses(n) == work.builder_uses(n, &ss[1..])?
                    {
                        self.bind_pending(n, b);
                        return Ok(1);
                    }
                    // yan-elab leaves unused temporaries where it lowers an expression twice;
                    // a std call without capabilities or `inout` arguments has no effect.
                    let pure = matches!(rhs, y::Rhs::Closure(_) | y::Rhs::Atom(y::Atom::Lit(..)))
                        || matches!(rhs, y::Rhs::Call(c)
                            if c.path.first().is_some_and(|p| p == "std")
                                && c.args.iter().all(|a| matches!(a, y::Arg::Value(y::Conv::Let, ..))));
                    if self.uses(n) == 0 && pure && !discarded(n) {
                        return Ok(1);
                    }
                    if pure {
                        self.pure.insert(n.clone());
                    }
                    let captured = self.capture_reads(n, ss.get(1));
                    if captured > 0 && self.uses(n) == 1 + captured {
                        let x = self.rhs(rhs)?;
                        self.bind_pending(n, Pending::Expr(x));
                        return Ok(1);
                    }
                    if self.uses(n) <= 1 && !super::stmt::crosses_handler(rhs, n, &ss[1..]) {
                        let x = self.rhs(rhs)?;
                        let Err(x) = self.fold_single_use(n, x) else {
                            return Ok(1);
                        };
                        // Read nowhere: a value of another type than `Unit` is dropped on
                        // purpose only by `_ = e`; a bare statement would be E312 (8.1, R374).
                        out.push(stmt(if discards_value(t) {
                            StmtKind::Assign {
                                target: e(ExprKind::Wild),
                                ty: None,
                                value: x,
                            }
                        } else {
                            StmtKind::Expr(x)
                        }));
                        return Ok(1);
                    }
                }
                let value = self.rhs(rhs)?;
                let ty = match self.marks.annotated(s) {
                    Some(true) => match ty(t) {
                        Ok(t) => Some(t),
                        Err(_) => {
                            self.marks.reject_stmt(s);
                            annotation(&value, t)?
                        }
                    },
                    Some(false) => None,
                    // A closure bound with a written type fails on its own (RFC 0109).
                    None if matches!(rhs, y::Rhs::Closure(c)
                        if closure_let::typed(n, c, &ss[1..], self.uses(n))) =>
                    {
                        Some(ty(t)?)
                    }
                    None => annotation(&value, t)?,
                };
                out.push(stmt(StmtKind::Assign {
                    target: name(n),
                    ty,
                    value,
                }));
            }
            K::Let {
                pat: y::Pat::Tuple(ps),
                rhs,
                ..
            } => {
                let mut names = Vec::new();
                for p in ps {
                    names.push(match p {
                        y::Pat::Bind(n) => name(n),
                        // A discarded component raises to the `_` target (#2693).
                        y::Pat::Wild => e(ExprKind::Wild),
                        _ => return no("a nested `let` pattern"),
                    });
                }
                let value = self.rhs(rhs)?;
                out.push(stmt(StmtKind::Assign {
                    target: e(ExprKind::Tuple(names)),
                    ty: None,
                    value,
                }));
            }
            // A value discarded on purpose raises to `_ = e` (8.1, R374).
            K::Let {
                pat: y::Pat::Wild,
                rhs,
                ..
            } => {
                let value = self.rhs(rhs)?;
                out.push(stmt(StmtKind::Assign {
                    target: e(ExprKind::Wild),
                    ty: None,
                    value,
                }));
            }
            K::Let { .. } => return no("this `let` pattern"),
            K::Assign { place, rhs, .. } => {
                let target = self.place(place)?;
                let concat = |c: &y::Call| (c.path.join(".") == "std.text.concat").then_some("+");
                if let y::Rhs::Call(c) = rhs
                    && let Some(op) = binary(&c.path.join(".")).or_else(|| concat(c))
                    && !COMPARE.contains(&op)
                    && let [
                        y::Arg::Value(_, a @ y::Atom::Name(an, _), _),
                        y::Arg::Value(_, b, _),
                    ] = c.args.as_slice()
                    && if place.projs.is_empty() {
                        *an == place.root
                    } else {
                        self.peek(a).is_some_and(|x| same(x, &target))
                    }
                {
                    if !place.projs.is_empty() {
                        self.pending.remove(an);
                    }
                    self.marks
                        .call_mark(c, &Mark::Operator)
                        .into_iter()
                        .for_each(|m| self.marks.accept(m));
                    let value = self.atom(b)?;
                    // Written `x = x op e`, which elaborates as `x op= e` does.
                    if let Some(m) = self.marks.stmt_mark(s, &Mark::Expanded) {
                        self.marks.accept(m);
                        let x = Box::new(target.clone());
                        out.push(stmt(StmtKind::Assign {
                            target,
                            ty: None,
                            value: e(ExprKind::Binary(op, x, Box::new(value))),
                        }));
                    } else {
                        out.push(stmt(StmtKind::AugAssign {
                            target,
                            op: aug(op),
                            value,
                        }));
                    }
                } else {
                    if let Some(m) = self.marks.stmt_mark(s, &Mark::Expanded) {
                        self.marks.refuse(m);
                    }
                    let value = self.rhs(rhs)?;
                    // `x: T = e` on a bound `x` assigns it (R214) and keeps its annotation.
                    let ty = match self.marks.stmt_mark(s, &Mark::Annotated) {
                        Some(m) if place.projs.is_empty() => match self.types.get(&place.root) {
                            Some(t) => {
                                self.marks.accept(m);
                                Some(ty(t)?)
                            }
                            None => {
                                self.marks.refuse(m);
                                None
                            }
                        },
                        _ => None,
                    };
                    out.push(stmt(StmtKind::Assign { target, ty, value }));
                }
            }
            K::Rhs(y::Rhs::Call(c))
                if BUILDERS.contains(&c.path.join(".").as_str())
                    && let Some(y::Arg::Value(y::Conv::Inout, y::Atom::Name(t, _), _)) =
                        c.args.first()
                    && self.pending.contains_key(t) =>
            {
                let vals = self.values(c);
                let xs = vals[1..]
                    .iter()
                    .map(|a| self.atom(a))
                    .collect::<R<Vec<_>>>()?;
                match (self.pending.get_mut(t), xs.as_slice()) {
                    (Some(Pending::List(v) | Pending::Set(v)), [x]) => v.push(x.clone()),
                    (Some(Pending::Dict(v)), [k, x]) => v.push((k.clone(), x.clone())),
                    _ => return no("a collection built in pieces"),
                }
            }
            K::Rhs(y::Rhs::Call(c))
                if matches!(
                    c.path.join(".").as_str(),
                    "std.dict.insert" | "std.collections.sorted_dict.insert" // `m[k] = v` passes the key by `let`; the method takes it by `sink`.
                ) && let [
                    y::Arg::Value(y::Conv::Inout, d, _),
                    y::Arg::Value(y::Conv::Let, k, _),
                    y::Arg::Value(_, v, _),
                ] = c.args.as_slice() =>
            {
                let d = self.atom(d)?;
                let k = self.atom(k)?;
                let value = self.atom(v)?;
                out.push(stmt(StmtKind::Assign {
                    target: e(ExprKind::Index(Box::new(d), Box::new(k))),
                    ty: None,
                    value,
                }));
            }
            K::Rhs(r) => {
                // A local named as a statement is a discard: elaboration writes no other.
                let discards = matches!(r, y::Rhs::Call(c) if self.std.returns_value(&c.path.join(".")))
                    || matches!(r, y::Rhs::Atom(y::Atom::Name(n, _)) if !generated(n));
                let x = self.rhs(r)?;
                out.push(stmt(if discards {
                    StmtKind::Assign {
                        target: e(ExprKind::Wild),
                        ty: None,
                        value: x,
                    }
                } else {
                    StmtKind::Expr(x)
                }));
            }
            K::If { cond, then, els } => {
                let c = self.atom(cond)?;
                let then = self.block(then)?;
                let els = els.as_ref().map(|b| self.block(b)).transpose()?;
                let mut arms = vec![(c, then)];
                let els = match els {
                    Some(b)
                        if b.stmts.len() == 1 && matches!(b.stmts[0].kind, StmtKind::If { .. }) =>
                    {
                        let StmtKind::If { arms: more, els } =
                            b.stmts.into_iter().next().expect("one").kind
                        else {
                            unreachable!("matched")
                        };
                        arms.extend(more);
                        els
                    }
                    els => els,
                };
                out.push(stmt(StmtKind::If { arms, els }));
            }
            K::Ret(a) => {
                let x = self.atom(a)?;
                let r = match x.kind {
                    ExprKind::Lit(Lit::None) if matches!(a, y::Atom::Lit(y::Literal::Unit, _)) => {
                        None
                    }
                    _ => Some(x),
                };
                out.push(stmt(StmtKind::Return(r)));
            }
            K::Fail(a) => {
                let x = self.atom(a)?;
                out.push(stmt(StmtKind::Fail(x)));
            }
            K::Loop { .. } if let Some(m) = guarded::shape(&s.kind) => {
                let m = self.guarded_match(m)?;
                out.push(m);
            }
            K::Loop { label, body, .. }
                if let Some(k) = self.iter_loop(label, &body.stmts, out)? =>
            {
                return Ok(k);
            }
            K::Loop { label, body, .. }
                if let Some((cond, rest)) = self.loop_test(label, &body.stmts)? =>
            {
                let b = self.loop_body(label, rest)?;
                out.push(stmt(StmtKind::While {
                    label: None,
                    cond,
                    contracts: Vec::new(),
                    body: b,
                }));
            }
            K::Loop { label, body, .. } => {
                let ss = &body.stmts;
                // `while c` is a loop whose first statement after `c`'s temporaries is
                // `if c {} else { break }`.
                let j = ss.iter().position(|s| {
                    !matches!(&s.kind,
                    K::Let { pat: y::Pat::Bind(n), .. } if generated(n))
                });
                let test = j.and_then(|j| match &ss[j].kind {
                    K::If { cond, then, els: Some(b) }
                        if then.stmts.is_empty()
                            && matches!(b.stmts.as_slice(),
                                [y::Stmt { kind: K::Break { label: l, value: None }, .. }] if l == label) =>
                    {
                        Some((j, cond.clone()))
                    }
                    _ => None,
                });
                let (cond, rest) = match test {
                    Some((j, c)) => {
                        let pre = self.stmts(&ss[..j])?;
                        if !pre.is_empty() {
                            return no("a loop condition with statements");
                        }
                        (self.atom(&c)?, &ss[j + 1..])
                    }
                    None => (e(ExprKind::Lit(Lit::Bool(true))), &ss[..]),
                };
                let b = self.loop_body(label, rest)?;
                out.push(stmt(StmtKind::While {
                    label: None,
                    cond,
                    contracts: Vec::new(),
                    body: b,
                }));
            }
            K::Break { label, value: None } if self.loops.last() == Some(label) => {
                out.push(stmt(StmtKind::Break))
            }
            K::Continue { label } if self.loops.last() == Some(label) => {
                out.push(stmt(StmtKind::Continue))
            }
            // The `break` that ends a guarded `match` case, left at the end of a join point's
            // body when the case's body ends in a join (R1369).
            K::Break { label, value: None } if self.leaving.last() == Some(label) => {}
            K::Break { .. } | K::Continue { .. } => {
                return no("a `break` or `continue` to an outer loop");
            }
            K::Jp {
                name: k,
                params,
                body,
            } => {
                if let Some(next) = ss.get(1)
                    && let Some(x) = match self.short_circuit(k, params, &next.kind)? {
                        Some(x) => Some(x),
                        None => self.fallback(k, &next.kind)?,
                    }
                {
                    let [y::Param::Value { name: v, ty: t, .. }] = params.as_slice() else {
                        return no("a join point with other than one parameter");
                    };
                    self.types.insert(v.clone(), t.clone());
                    let (names, k) = destructured(v, &body.stmts);
                    if names.is_empty() {
                        self.bind_pending(v, Pending::Expr(x));
                    } else {
                        out.push(stmt(StmtKind::Assign {
                            target: tuple_target(&names),
                            ty: None,
                            value: x,
                        }));
                    }
                    out.extend(self.stmts(&body.stmts[k..])?);
                    return Ok(2);
                }
                return no("join points");
            }
            K::Match { scrutinee: a, arms } => {
                let scrutinee = self.atom(a)?;
                let mut cases = Vec::new();
                for (p, b) in arms {
                    let (pat, rest) = self.arm_pat(a, p, &b.stmts, false)?;
                    cases.push(Case {
                        pat,
                        span: AT,
                        guard: None,
                        body: Block {
                            inline: false,
                            stmts: self.stmts(rest)?,
                        }
                        .into(),
                    });
                }
                out.push(stmt(StmtKind::Match { scrutinee, cases }));
            }
            K::With {
                name: n,
                dyn_: false,
                handler,
                body,
            } => {
                let h = self.atom(handler)?;
                let body = self.handler_body(body)?;
                let kind = if n == "supervisor" {
                    WithKind::Supervisor(h)
                } else {
                    WithKind::Bind(n.clone(), h)
                };
                out.push(stmt(StmtKind::With { kind, body }));
            }
            K::Deadline { at, body, shield } => {
                let at = self.atom(at)?;
                let body = self.block(body)?;
                out.push(stmt(StmtKind::With {
                    kind: if *shield {
                        WithKind::Shield(at)
                    } else {
                        WithKind::Deadline(at)
                    },
                    body,
                }));
            }
            K::Assert(x) => {
                let x = self.pure(x)?;
                if out.is_empty() && self.marks.marked_pre(s) {
                    self.pre.push(x);
                } else if self.marks.marked_post(s) {
                    if !self.post.contains(&x) {
                        self.post.push(x);
                    }
                } else {
                    out.push(stmt(StmtKind::Assert(x)));
                }
            }
            K::Unreachable => out.push(stmt(StmtKind::Unreachable)),
            K::Drop(_) => {}
            other => return no(format!("this statement: {}", kind_name(other))),
        }
        Ok(1)
    }
}

/// Whether a value of type `t` left unused is a discard: anything but `Unit` and `Never`.
fn discards_value(t: &y::Type) -> bool {
    !matches!(t, y::Type::Named(n) if n.args.is_empty() && matches!(n.path.as_slice(), [p] if p == "Unit" || p == "Never"))
}

/// yan-elab's binder for an owned value discarded with `_ = e` (`_wN`), which drop elaboration
/// frees. It is never an unused temporary, so `_ = d[k]` raises back with its `_ =` (#2694).
fn discarded(n: &str) -> bool {
    generated(n) && n.starts_with("_w")
}
