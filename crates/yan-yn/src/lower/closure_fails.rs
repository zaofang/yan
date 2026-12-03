//! Failure inference (15.3) and failing closures (4.6): a closure's `?` and `fail` raise into
//! the function that writes it only where the closure's failure passes up. A call that takes it
//! and is handled at the call (`else`, `try`, a binding at a `Result` type) handles it (R1173),
//! and so does such a call of a closure bound by `let` (R1199), so neither counts (#2662 item 2).
//! A closure bound by `let`, or a copy of one (`let h = g`, an `if` result), counts once it is
//! used anywhere else, or when it is never used (elaboration then reports it, E310).

use super::*;

/// What a closure's body raises: the functions it calls under `?` and the types it fails with.
type Facts = (HashSet<String>, HashSet<String>);

/// The closures bound by `let` in the function being inferred.
#[derive(Default)]
pub(super) struct Closures {
    /// What each raises, counted once it is used where its failure passes up.
    pending: HashMap<String, Facts>,
    /// Those used where their failure does not pass up: handled at a call, or copied.
    placed: HashSet<String>,
}

impl Names {
    /// `n` is read where the failure of a closure it names passes up.
    pub(super) fn closure_use(&mut self, n: &str) {
        if let Some((t, f)) = self.closures.pending.get(n) {
            let (t, f) = (t.clone(), f.clone());
            self.tried.extend(t);
            self.fails.extend(f);
        }
    }

    /// The function's body is walked: a closure bound by `let` and never used counts.
    pub(super) fn closures_settle(&mut self) {
        let pending: Vec<String> = self.closures.pending.keys().cloned().collect();
        for n in pending {
            self.closure_rebound(&n);
        }
    }

    /// `n` is bound again, so the closure it named can no longer be used: it counts unless it
    /// was placed.
    fn closure_rebound(&mut self, n: &str) {
        if let Some((t, f)) = self.closures.pending.remove(n)
            && !self.closures.placed.remove(n)
        {
            self.tried.extend(t);
            self.fails.extend(f);
        }
    }

    /// `n` is a closure placed where its failure does not pass up.
    fn closure_placed(&mut self, n: &str, at: Span) -> bool {
        if !self.closures.pending.contains_key(n) {
            return false;
        }
        self.entry(n.to_owned()).or_insert(at);
        self.closures.placed.insert(n.to_owned());
        true
    }

    /// What walking with `f` raises, kept apart from the function's own.
    fn scratch(&mut self, f: impl FnOnce(&mut Self)) -> Facts {
        let tried = std::mem::take(&mut self.tried);
        let fails = std::mem::take(&mut self.fails);
        f(self);
        (
            std::mem::replace(&mut self.tried, tried),
            std::mem::replace(&mut self.fails, fails),
        )
    }

    /// Whether `e` is a closure value: a lambda, a closure bound by `let`, or an `if` choosing
    /// between them.
    fn closure_shaped(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Lambda { .. } => true,
            ExprKind::Name(n) => self.closures.pending.contains_key(n),
            ExprKind::Paren(x) => self.closure_shaped(x),
            ExprKind::If {
                then, otherwise, ..
            } => self.closure_shaped(then) && self.closure_shaped(otherwise),
            _ => false,
        }
    }
}

/// The closure value `e` ([`Names::closure_shaped`]): what it may raise when called. An `if`'s
/// condition is not part of it.
fn closure_facts(e: &Expr, names: &mut Names, bound: &mut HashSet<String>) -> Facts {
    match &e.kind {
        ExprKind::Paren(x) => closure_facts(x, names, bound),
        ExprKind::Name(n) => {
            names.closure_placed(n, e.span);
            names.closures.pending.get(n).cloned().unwrap_or_default()
        }
        ExprKind::If {
            cond,
            then,
            otherwise,
        } => {
            expr_names(cond, names, bound);
            let (mut t, mut f) = closure_facts(then, names, bound);
            let (t2, f2) = closure_facts(otherwise, names, bound);
            t.extend(t2);
            f.extend(f2);
            (t, f)
        }
        _ => names.scratch(|names| expr_names(e, names, bound)),
    }
}

/// `let pattern: ty = value`. A closure value bound to a name waits to be used; a binding at a
/// `Result` type handles the call it binds.
pub(super) fn let_names(
    pattern: &Pattern,
    ty: Option<&Type>,
    value: &Expr,
    names: &mut Names,
    bound: &mut HashSet<String>,
) {
    if let PatKind::Bind(n) = &pattern.kind
        && names.closure_shaped(value)
    {
        let facts = closure_facts(value, names, bound);
        names.closure_rebound(n);
        names.closures.pending.insert(n.clone(), facts);
        return;
    }
    if let PatKind::Bind(n) = &pattern.kind {
        names.closure_rebound(n);
    }
    let result = ty.is_some_and(|t| {
        matches!(&t.kind, TypeKind::Path { path, .. } if path.last().is_some_and(|p| p == "Result"))
    });
    if result {
        handled_names(value, names, bound);
    } else {
        expr_names(value, names, bound);
    }
}

/// `e` handled at the call (`e else ...`, `try e`): the closures a call takes, and a closure
/// bound by `let` that it calls, fail into the handler, not this function.
pub(super) fn handled_names(e: &Expr, names: &mut Names, bound: &mut HashSet<String>) {
    let ExprKind::Call(f, args) = &e.kind else {
        if let ExprKind::Paren(x) = &e.kind {
            return handled_names(x, names, bound);
        }
        return expr_names(e, names, bound);
    };
    match &f.kind {
        ExprKind::Name(n) if names.closure_placed(n, f.span) => {}
        _ => expr_names(f, names, bound),
    }
    for a in args {
        match &a.kind {
            ArgKind::Value(x) if names.closure_shaped(x) => {
                closure_facts(x, names, bound);
            }
            ArgKind::Value(x) | ArgKind::Ref(x) | ArgKind::Become(x) => expr_names(x, names, bound),
            ArgKind::Pun => {
                if let Some(l) = &a.label
                    && !names.closure_placed(l, a.span)
                {
                    names.entry(l.clone()).or_insert(a.span);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    const CHECK: &str = "type Bad = { code: int }\n\n\
        check(x: int) -> int fail Bad =\n  if x < 0\n    fail Bad(code: x)\n  x\n\n\
        plain(f: (int) -> int, x: int) -> int = f(x)\n\n";

    /// The failure inferred for each function of `CHECK` + `src` named in `names`.
    fn inferred(src: &str, names: &[&str]) -> Vec<(String, Vec<yan_hir::Type>)> {
        let src = format!("{CHECK}{src}");
        let (m, diags) = crate::parse("t.yn", &src);
        assert!(diags.is_empty(), "{diags:?}");
        let (h, _) = crate::lower("t.yn", &src, &m).expect("lowers");
        names
            .iter()
            .map(|n| {
                let fail = h
                    .items
                    .iter()
                    .find_map(|i| match &i.kind {
                        yan_hir::ItemKind::Func(f) if f.name == *n => {
                            Some(f.ret.as_ref().map(|r| r.fail.clone()).unwrap_or_default())
                        }
                        _ => None,
                    })
                    .expect("declared");
                ((*n).to_owned(), fail)
            })
            .collect()
    }

    #[test]
    fn a_closure_handled_at_the_call_that_takes_it_is_not_inferred() {
        let src = "tried(x: int) -> int =\n  let r = try plain(v -> check(v)?, x)\n  \
                   match r\n    Ok(value: v) -> v\n    Err(error: e) -> e.code\n\n\
                   handled(x: int) -> int = plain(v -> check(v)?, x) else e -> e.code\n\n\
                   sorts(xs: List[int]) -> List[int] = sorted(xs, key: v -> check(v)?) else e -> []\n\n\
                   bound(x: int) -> int =\n  let r: Result[int, Bad] = plain(v -> check(v)?, x)\n  \
                   match r\n    Ok(value: v) -> v\n    Err(error: e) -> e.code\n\n\
                   named(x: int) -> int =\n  let g: (int) -> int = v -> check(v)?\n  \
                   plain(g, x) else e -> e.code\n\n\
                   direct(x: int) -> int =\n  let g: (int) -> int = v -> check(v)?\n  \
                   g(x) else e -> e.code\n\n\
                   picked(c: bool, x: int) -> int =\n  let k: (int) -> int = v -> v\n  \
                   let g: (int) -> int = v -> check(v)?\n  let h = if c then g else k\n  \
                   h(x) else e -> e.code\n\n\
                   inner(x: int) -> int = plain(v -> plain(w -> check(w)?, v), x) else e -> 0\n";
        let names = [
            "tried", "handled", "sorts", "bound", "named", "direct", "picked", "inner",
        ];
        for (n, fail) in inferred(src, &names) {
            assert!(fail.is_empty(), "{n}: {fail:?}");
        }
    }

    #[test]
    fn a_closure_whose_failure_passes_up_is_inferred() {
        let src = "bare(x: int) -> int = plain(v -> check(v)?, x)\n\n\
                   propagated(x: int) -> int =\n  let g: (int) -> int = v -> check(v)?\n  g(x)?\n\n\
                   copied(x: int) -> int =\n  let g: (int) -> int = v -> check(v)?\n  \
                   let h = g\n  plain(h, x)\n\n\
                   unused(x: int) -> int =\n  let g: (int) -> int = v -> check(v)?\n  x\n\n\
                   cond(c: int, x: int) -> int =\n  let k: (int) -> int = v -> v\n  \
                   let h = if check(c)? > 0 then k else k\n  h(x) else e -> 0\n";
        let names = ["bare", "propagated", "copied", "unused", "cond"];
        for (n, fail) in inferred(src, &names) {
            assert_eq!(fail, vec![yan_hir::Type::bare("Bad")], "{n}");
        }
    }
}
