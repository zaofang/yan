//! A streaming `par for`, one whose body has type unit, is a call on the bound `sched` handler
//! (3, 9.1, 9.3; RFC 0145 D4): its body becomes a `par` closure passed to `std.sched.par_each`,
//! or `par_each_concurrent` under `par concurrent`, with the iterable as the `iter[T]` the items
//! pull and the written `limit:`, so Yan Core sees each item as a task and the one check of a
//! `par` argument applies to the body (R1292), as for the collecting form (`par_map.rs`).
//! A `continue` ends its item. A `break`, a `return`, a `become` or a labelled jump would leave
//! the item for the enclosing function while other items run, so each is refused, and a name
//! the body binds is its item's own, so it is not visible after the loop.

use super::*;

/// The streaming `par for` bodies being lowered and the names their items bind.
#[derive(Default)]
pub(super) struct State {
    /// The `loops` depth each enclosing body opened at, innermost last.
    items: Vec<usize>,
    /// The names a body bound, which no statement after its `par for` may read.
    bound: HashSet<String>,
}

impl Lower<'_, '_, '_> {
    /// `par [concurrent] [(limit = n)] for target in iter: body`, whose body has type unit.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn par_each(
        &mut self,
        concurrent: bool,
        limit: Option<&j::Expr>,
        target: &[String],
        iter: &j::Expr,
        contracts: &[j::LoopContract],
        body: &[j::Stmt],
        at: Span,
    ) -> R<()> {
        if concurrent && self.sched.not_concurrent {
            self.err("E708", at, yan_diag::message("E708", &[]));
        }
        if !contracts.is_empty() {
            return unsupported(yan_diag::message("E017.par_for_contracts", &[]));
        }
        self.no_capability_names(target.iter().map(String::as_str), at);
        // The written limit, or 0 for the handler's width (RFC 0145 D4).
        let limit = match limit {
            Some(l) => {
                let (a, t) = self.atom(l, Some(&Ty::Int))?;
                self.expect(&t, &Ty::Int, l.span);
                a
            }
            None => Atom::Lit(Literal::Int("0".into()), at),
        };
        let Some((it, item)) = self.par_stream(iter, at)? else {
            return Ok(());
        };
        let f = self.par_each_body(target, &item, body, at)?;
        // The iterator's failing closures are pulled by the call, so their failure is its (R399,
        // R1173).
        if let Atom::Name(n, _) = &it
            && let Some(fc) = self.failing.get_mut(n)
        {
            fc.passed = true;
            self.passes_failing = Some(fc.clone());
        }
        let path = yan_core::std_call::PAR_EACH[usize::from(concurrent)];
        let c = call(
            path,
            vec![item.targ()],
            vec![
                let_arg(it),
                let_arg(limit),
                let_arg(Atom::Name(f.clone(), at)),
            ],
            at,
        );
        self.emit(StmtKind::Rhs(Rhs::Call(c)), at);
        self.unhandled();
        Ok(())
    }

    /// The items of a streaming `par for` as the `iter[T]` the call pulls, and `T`: an
    /// iterator as it is, so a stream still streams, and any other iterable through the list of
    /// its elements in iteration order (`par_items`), as `for` reads it. `None` after an error
    /// was reported.
    fn par_stream(&mut self, iter: &j::Expr, at: Span) -> R<Option<(Atom, Ty)>> {
        let items = if self.is_range(iter) {
            self.par_items(iter, at)?
        } else {
            let (xs, t) = self.atom(iter, None)?;
            // A `StrView` iterates the chars of its `str`.
            let (xs, t) = self.str_of_view(&Ty::Str, xs, t, iter.span);
            if let Ty::Coll("iter", ts) = &t {
                return Ok(Some((xs, ts[0].clone())));
            }
            self.items_of(xs, t, at)?
        };
        let Some((xs, e)) = items else {
            return Ok(None);
        };
        let get = call(
            "std.list.iter",
            vec![e.targ()],
            vec![let_arg(xs)],
            iter.span,
        );
        // The `.iter()` is elaboration's, so raise prints `par for x in xs` (R565).
        self.cx
            .origins
            .push((iter.span, yan_surface::Inserted::Conversion));
        let it = Ty::Coll("iter", vec![e.clone()]);
        Ok(Some((self.tmp(&it, Rhs::Call(get), iter.span), e)))
    }

    /// `iter` is a call of the std `range`, which no local hides.
    pub(super) fn is_range(&self, iter: &j::Expr) -> bool {
        matches!(&iter.kind, j::ExprKind::Call(f, _)
            if matches!(&f.kind, j::ExprKind::Name(n) if n == "range" && !self.locals.contains_key(n)))
    }

    /// The body of a streaming `par for` as a `par` closure of one item of type `item` that
    /// returns unit, bound to a fresh local. Its captures come from the one scan of a closure's
    /// captures over the body's statements (`captures_of`).
    fn par_each_body(
        &mut self,
        target: &[String],
        item: &Ty,
        body: &[j::Stmt],
        at: Span,
    ) -> R<String> {
        let param = match target {
            [n] => n.clone(),
            _ => self.fresh("p"),
        };
        let bound: Vec<String> = target.iter().cloned().chain([param.clone()]).collect();
        let scoped = super::subexprs::scoped_exprs(&bound, body);
        let captures = self.captures_of(scoped.iter().map(|(b, e)| (b.as_slice(), *e)).collect());
        let calls = self.fn_calls.len();
        let gone: HashSet<String> = self.gone.keys().cloned().collect();
        let (block, fail) = self.closure_block(None, |l| {
            l.declare(&param, item.clone());
            if target.len() != 1 {
                let p = Rhs::Atom(Atom::Name(param.clone(), at));
                l.bind_target(target, item, p, at, at);
            }
            l.par_each.items.push(l.loops.len());
            let r = l.stmts(body);
            l.par_each.items.pop();
            r?;
            l.emit(StmtKind::Ret(Atom::Lit(Literal::Unit, at)), at);
            l.unhandled();
            Ok(())
        })?;
        // Each name the body bound is its item's own (9.3).
        let mine: Vec<String> = (self.gone.keys())
            .filter(|n| !gone.contains(*n) && !bound.contains(n) && !n.starts_with('_'))
            .cloned()
            .collect();
        self.par_each.bound.extend(mine);
        // Each item handles its own failures (E712, R349); `first_failure` has reported a written
        // `?` or `fail`, so this is one the body raises another way.
        if fail.is_some() && first_failure(body).is_none() {
            self.err("E712", at, yan_diag::message("E712", &[]));
        }
        Ok(self.par_closure(
            param,
            item,
            (block, Ty::Unit, None),
            captures,
            calls,
            at,
            at,
        ))
    }

    /// A `return`, `become`, `break`, `continue` or labelled jump that leaves the streaming
    /// `par for` body being lowered, if `s` is one: a `continue` ends the item, which returns
    /// unit; each other one is refused. `false` for a statement that stays in the item.
    pub(super) fn par_item_exit(&mut self, s: &j::Stmt) -> bool {
        use j::StmtKind as K;
        let Some(&base) = self.par_each.items.last() else {
            return false;
        };
        // A labelled jump to a loop outside the body leaves the item too.
        let out = match &s.kind {
            K::BreakTo(n) | K::ContinueTo(n) => {
                !(self.loops[base..].iter()).any(|(_, l)| l.as_deref() == Some(n.as_str()))
            }
            _ => false,
        };
        let key = match &s.kind {
            K::Return(_) => "E730.return",
            K::Become(_) => "E730.become",
            K::Break if self.loops.len() == base => "E730.break",
            K::Continue if self.loops.len() == base => {
                self.emit(StmtKind::Ret(Atom::Lit(Literal::Unit, s.span)), s.span);
                return true;
            }
            K::BreakTo(_) | K::ContinueTo(_) if out => "E730.label",
            _ => return false,
        };
        self.err("E730", s.span, yan_diag::message(key, &[]));
        true
    }

    /// E200 for a read after its `par for` of the name `n` a streaming body bound, which is
    /// each item's own (9.3); `None` for any other name.
    pub(super) fn par_item_name(&mut self, n: &str, at: Span) -> Option<(Rhs, Ty)> {
        if !self.par_each.bound.contains(n) || self.locals.contains_key(n) {
            return None;
        }
        self.err(
            "E200",
            at,
            yan_diag::message("E200.par_for_item_binding", &[("n", n)]),
        );
        Some((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err))
    }
}
