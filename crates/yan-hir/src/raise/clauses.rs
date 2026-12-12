//! A `pre` or `post` that elaboration lowered to a call of a generated helper raises as the
//! expression the helper returns, and `old_p` in a `post` as `old(p)` (8.5, R882).

use super::*;

thread_local! {
    /// The expression each helper of the module returns, by name.
    static HELPERS: RefCell<HashMap<String, Expr>> = RefCell::default();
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
            HELPERS.with(|h| h.borrow_mut().insert(f.path[0].clone(), e.clone()));
        }
    }
    Ok(())
}

/// Clause `x` of a function with parameters `params` as written: its helper's expression, or
/// `x` itself.
pub(super) fn clause(x: &y::Expr, b: &mut Fold, params: &[String]) -> R<Expr> {
    let helper = match x {
        y::Expr::Call(c) if is_helper(&c.path) => {
            HELPERS.with(|h| h.borrow().get(&c.path[0]).cloned())
        }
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
