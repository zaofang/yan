//! Written local names from the name table (R519, R559). Elaboration names a local spelled like
//! a variant otherwise in Yan Core, since a bare name there that names a variant is that variant
//! (R1558, #4492), and keeps the written name in the item's name table: local `%k` of the hashed
//! text is `names[k]` of the item's hash and was written `trivia.name(item, k)`. Raise reads the
//! Yan Core names, so a bare name prints as a binder, and the item it made then takes back each
//! written name. A Yan Core name elaboration gives one is the name of no other local, item or
//! variant of the module, so each of its uses is that local.

use super::*;

/// `it`, raised from the item with key `key` whose locals are `names` in binding order, with
/// the written name of each local whose name differs in `trivia`'s name table.
pub(super) fn restore(it: &mut Item, names: &[y::Name], trivia: &TriviaTable, key: &str) {
    let map: HashMap<&str, &str> = (names.iter().enumerate())
        .filter_map(|(k, n)| Some((n.as_str(), trivia.name(key, k)?)))
        .filter(|(n, w)| n != w)
        .collect();
    if map.is_empty() {
        return;
    }
    let r = Restore(map);
    match &mut it.kind {
        ItemKind::Func(f) | ItemKind::Lemma(f) | ItemKind::Sub(f) => r.func(f),
        ItemKind::Impl(i) => (i.fns.iter_mut().chain(&mut i.subs)).for_each(|(_, f)| r.func(f)),
        ItemKind::Trait(t) => {
            (t.sigs.iter_mut().chain(t.derived.iter_mut().flatten())).for_each(|(_, f)| r.func(f))
        }
        _ => {}
    }
}

/// Yan Core name to written name.
struct Restore<'a>(HashMap<&'a str, &'a str>);

impl Restore<'_> {
    fn name(&self, n: &mut Name) {
        if let Some(w) = self.0.get(n.as_str()) {
            *n = (*w).to_owned();
        }
    }

    fn func(&self, f: &mut FuncDef) {
        let Some(b) = &mut f.body else { return };
        for c in &mut b.contracts {
            match c {
                Contract::Pre(e) | Contract::Post(e) | Contract::Decreases(e) => self.expr(e),
                Contract::Cost { steps, alloc } => {
                    steps.iter_mut().chain(alloc).for_each(|e| self.expr(e))
                }
                Contract::Ex { expr, with, .. } => {
                    self.expr(expr);
                    with.iter_mut().for_each(|(_, e)| self.expr(e));
                }
            }
        }
        self.stmts(&mut b.stmts);
    }

    fn stmts(&self, ss: &mut [Stmt]) {
        ss.iter_mut().for_each(|s| self.stmt(s));
    }

    fn contracts(&self, cs: &mut [LoopContract]) {
        for c in cs {
            match c {
                LoopContract::Invariant(e) | LoopContract::Decreases(e) => self.expr(e),
            }
        }
    }

    fn stmt(&self, s: &mut Stmt) {
        match &mut s.kind {
            StmtKind::Expr(e)
            | StmtKind::Yield(e)
            | StmtKind::Become(e)
            | StmtKind::Fail(e)
            | StmtKind::Assert(e) => self.expr(e),
            StmtKind::Assign { target, value, .. } | StmtKind::AugAssign { target, value, .. } => {
                self.expr(target);
                self.expr(value);
            }
            StmtKind::Ghost { name, value, .. } => {
                self.name(name);
                self.expr(value);
            }
            StmtKind::Bind { target, value, .. } => {
                self.name(target);
                self.expr(value);
            }
            StmtKind::Return(e) => e.iter_mut().for_each(|e| self.expr(e)),
            StmtKind::Unsafe(b) => self.stmts(b),
            StmtKind::StageIf { cond, then, els } => {
                self.expr(cond);
                self.stmts(then);
                els.iter_mut().for_each(|b| self.stmts(b));
            }
            StmtKind::StageFor { target, iter, body } => {
                self.name(target);
                self.expr(iter);
                self.stmts(body);
            }
            StmtKind::Asm { args, .. } => {
                for a in args {
                    match a {
                        AsmArg::Operand { value, .. } => self.expr(value),
                        AsmArg::Typed { name, .. } => self.name(name),
                        AsmArg::ClobberAbi(_) | AsmArg::Option(_) => {}
                    }
                }
            }
            StmtKind::If { arms, els } => {
                for (c, b) in arms {
                    self.expr(c);
                    self.stmts(&mut b.stmts);
                }
                els.iter_mut().for_each(|b| self.stmts(&mut b.stmts));
            }
            StmtKind::While {
                cond,
                contracts,
                body,
                ..
            } => {
                self.expr(cond);
                self.contracts(contracts);
                self.stmts(body);
            }
            StmtKind::For {
                target,
                iter,
                contracts,
                body,
                ..
            }
            | StmtKind::Par {
                body:
                    ParBody::For {
                        target,
                        iter,
                        contracts,
                        body,
                    },
                ..
            } => {
                target.iter_mut().for_each(|n| self.name(n));
                self.expr(iter);
                self.contracts(contracts);
                self.stmts(body);
            }
            StmtKind::Par {
                limit,
                body: ParBody::Block(b),
                ..
            } => {
                limit.iter_mut().for_each(|e| self.expr(e));
                self.stmts(b);
            }
            StmtKind::Match { scrutinee, cases } => {
                self.expr(scrutinee);
                for c in cases {
                    self.pat(&mut c.pat);
                    c.guard.iter_mut().for_each(|e| self.expr(e));
                    self.stmts(&mut c.body_mut().stmts);
                }
            }
            StmtKind::With { kind, body } => {
                match kind {
                    WithKind::Bind(n, e) => {
                        self.name(n);
                        self.expr(e);
                    }
                    WithKind::Deadline(e)
                    | WithKind::Timeout(e)
                    | WithKind::Shield(e)
                    | WithKind::Supervisor(e) => self.expr(e),
                }
                self.stmts(&mut body.stmts);
            }
            StmtKind::Select(arms) => {
                for a in arms {
                    self.expr(&mut a.op);
                    a.pat.iter_mut().for_each(|p| self.pat(p));
                    self.stmts(&mut a.body.stmts);
                }
            }
            StmtKind::Break
            | StmtKind::Continue
            | StmtKind::BreakTo(_)
            | StmtKind::ContinueTo(_)
            | StmtKind::Pass
            | StmtKind::Unreachable
            | StmtKind::Reveal(_) => {}
        }
    }

    /// A pattern's captures: a bare one-segment name, and an `as` name.
    fn pat(&self, p: &mut Pat) {
        match p {
            Pat::Path { path, args: None } if path.len() == 1 => self.name(&mut path[0]),
            Pat::Path { args, .. } => (args.iter_mut().flatten()).for_each(|(_, q)| self.pat(q)),
            Pat::Tuple(ps) => ps.iter_mut().for_each(|q| self.pat(q)),
            Pat::As(q, n) => {
                self.pat(q);
                self.name(n);
            }
            Pat::Lit(e) => self.expr(e),
            Pat::Wild => {}
        }
    }

    fn expr(&self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Name(n) => self.name(n),
            ExprKind::Lambda(params, _) => params.iter_mut().for_each(|n| self.name(n)),
            ExprKind::Comp { target, .. } => target.iter_mut().for_each(|n| self.name(n)),
            ExprKind::Fallback(_, fb) => match &mut **fb {
                Fallback::Bind(n, _) => self.name(n),
                Fallback::Block(n, ss) => {
                    n.iter_mut().for_each(|n| self.name(n));
                    self.stmts(ss);
                }
                _ => {}
            },
            _ => {}
        }
        children_mut(e, &mut |c| self.expr(c));
    }
}
