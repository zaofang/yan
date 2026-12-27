//! A `pre` or `post` that elaboration lowered to a call of a generated helper raises as the
//! expression the helper returns, and `old_p` in a `post` as `old(p)` (8.5, R882).

use super::*;

thread_local! {
    /// The parameter names of each helper of the module and the expression it returns, by name.
    static HELPERS: RefCell<HashMap<String, (Vec<String>, Expr)>> = RefCell::default();
}

/// Whether `path` names a clause helper.
pub(super) fn is_helper(path: &[String]) -> bool {
    matches!(path, [p] if p.starts_with("__pre_") || p.starts_with("__post_"))
}

/// Records the expression of each clause helper of `m`, raised by `raise`.
pub(super) fn declare(
    m: &y::Module,
    mut raise: impl FnMut(&y::Item, &y::FnDef) -> R<FuncDef>,
) -> R<()> {
    HELPERS.with(|h| h.borrow_mut().clear());
    for it in &m.items {
        let y::ItemKind::Fn(f) = &it.kind else {
            continue;
        };
        if !is_helper(&f.path) {
            continue;
        }
        if let Some(b) = raise(it, f)?.body
            && let [
                Stmt {
                    kind: StmtKind::Return(Some(e)),
                    ..
                },
            ] = b.stmts.as_slice()
        {
            let params = f
                .params
                .iter()
                .map(|p| match p {
                    y::Param::Value { name, .. } | y::Param::Cap { name, .. } => name.clone(),
                })
                .collect();
            HELPERS.with(|h| {
                h.borrow_mut()
                    .insert(f.path[0].clone(), (params, e.clone()))
            });
        }
    }
    Ok(())
}

/// Clause `x` of a function with parameters `params` as written: its helper's expression, or
/// `x` itself. Only a call that passes each helper parameter its own name, as elaboration
/// writes it, is the helper's expression; any other call keeps its arguments.
pub(super) fn clause(x: &y::Expr, b: &mut Fold, params: &[String]) -> R<Expr> {
    let helper = match x {
        y::Expr::Call(c) if is_helper(&c.path) => HELPERS
            .with(|h| h.borrow().get(&c.path[0]).cloned())
            .filter(|(names, _)| {
                names.len() == c.args.len()
                    && c.args.iter().zip(names).all(|(a, n)| match a {
                        y::Arg::Value(_, y::Atom::Name(m, _), _) | y::Arg::Cap(m, _) => m == n,
                        y::Arg::Value(..) | y::Arg::Place(..) => false,
                    })
            })
            .map(|(_, e)| e),
        _ => None,
    };
    let mut e = match helper {
        Some(e) => e,
        None => b.pure(x)?,
    };
    old(&mut e, params, &[]);
    Ok(e)
}

/// Each free `old_p` of `e` for a parameter `p` as `old(p)`; `bound` are the names a
/// comprehension, closure or fallback around `e` binds, which are not snapshots.
fn old(e: &mut Expr, params: &[String], bound: &[String]) {
    if let ExprKind::Name(n) = &e.kind
        && let Some(p) = n.strip_prefix("old_")
        && params.iter().any(|q| q == p)
        && !params.contains(n)
        && !bound.contains(n)
    {
        let arg = Arg {
            name: None,
            kind: ArgKind::Expr(name(p)),
            span: AT,
        };
        e.kind = ExprKind::Call(Box::new(name("old")), vec![arg]);
        return;
    }
    children_scoped_mut(e, &mut |c, more| {
        let bound: Vec<String> = bound.iter().chain(more).cloned().collect();
        old(c, params, &bound);
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use yan_surface::TriviaTable;

    struct NoStd;
    impl Std for NoStd {
        fn inserted(&self, _: &str) -> bool {
            false
        }
        fn type_module(&self, _: &str) -> Option<String> {
            None
        }
        fn params(&self, _: &str) -> Option<Vec<super::super::StdParam>> {
            None
        }
        fn returns_value(&self, _: &str) -> bool {
            false
        }
        fn bounds(&self, _: &str) -> Vec<Vec<String>> {
            Vec::new()
        }
    }

    fn pre_of(args: &str) -> ExprKind {
        let src = format!(
            "module m\n\nfn __pre_f_0(let a: i64, let b: i64) -> bool {{\n    let _t1: bool = gt_i64(let a, let b)\n    jp _k2(sink _v3: bool) {{\n        ret _v3\n    }}\n    if _t1 {{\n        let _t4: bool = gt_i64(let b, let 0)\n        jump _k2(_t4)\n    }} else {{\n        jump _k2(false)\n    }}\n}}\n\nfn f(let a: i64, let b: i64) -> i64\n    requires __pre_f_0({args})\n{{\n    ret a\n}}\n"
        );
        let (m, d) = yan_core::parse("m.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        let h = super::super::raise(&m.expect("parses"), &TriviaTable::default(), &NoStd)
            .expect("raises")
            .module;
        h.items
            .iter()
            .find_map(|i| match &i.kind {
                ItemKind::Func(f) if f.name == "f" => match &f.body.as_ref()?.contracts[..] {
                    [Contract::Pre(e)] => Some(e.kind.clone()),
                    _ => None,
                },
                _ => None,
            })
            .expect("f with one pre")
    }

    /// A helper call raises as the helper's expression only when it passes each parameter its
    /// own name; with the arguments swapped it stays a call.
    #[test]
    fn a_helper_call_with_other_arguments_keeps_them() {
        let k = pre_of("let a, let b");
        assert!(!matches!(k, ExprKind::Call(..)), "{k:?}");
        assert!(matches!(pre_of("let b, let a"), ExprKind::Call(..)));
    }
}
