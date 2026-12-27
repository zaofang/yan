//! Top-level values that are not stage-0 constants (RFC 0139, 6.3). A top-level `let` whose type
//! reaches a `RawCell` is E344 (D1). A `Lazy` is the one other top-level value: `let name:
//! Lazy[T] = Lazy(f)` (Yan Agent `name: Lazy[T] = Lazy[T](f)`), `f` a function with no
//! parameters, becomes the Yan Core item `lazy name: T = f` (D2, D3), which `yan-check` checks:
//! its capabilities (E714) and whether `T` is Sync (E344).

use yan_core::ast as y;
use yan_core::auto_traits::{Global, global_misfit};
use yan_hir as j;

use crate::{Globals, R, Ty, refuse, unsupported};

/// The Core item of the top-level `let name = value` when its type decides it: a `lazy` item
/// for a `Lazy`, E344 for a type that reaches a `RawCell`. `None` leaves an ordinary constant.
pub(crate) fn item(
    g: &Globals,
    vis: y::Vis,
    name: &str,
    value: &j::Expr,
) -> R<Option<y::ItemKind>> {
    let t = &g.consts[name];
    if let Ty::Coll("Lazy", ts) = t {
        return lazy(g, vis, name, &ts[0], value).map(Some);
    }
    if global_misfit(&|n| g.decl(n), &t.core(), false) == Some(Global::Interior) {
        let ty = t.to_string();
        return refuse("E344", yan_diag::message("E344.interior", &[("ty", &ty)]));
    }
    Ok(None)
}

/// `Lazy[T](f)` or `Lazy(f)`, where `f` names a module function with no parameters that returns
/// the declared `T` and cannot fail.
fn lazy(g: &Globals, vis: y::Vis, name: &str, t: &Ty, value: &j::Expr) -> R<y::ItemKind> {
    let not_a_function = || {
        unsupported(
            "a top-level `Lazy` whose value is not `Lazy(f)` with `f` a function of the module \
             with no parameters (RFC 0139 D2, #2326)",
        )
    };
    let j::ExprKind::Call(callee, args) = &value.kind else {
        return not_a_function();
    };
    let named_lazy = |e: &j::Expr| matches!(&e.kind, j::ExprKind::Name(n) if n == "Lazy");
    let is_lazy = match &callee.kind {
        j::ExprKind::Index(b, _) => named_lazy(b),
        _ => named_lazy(callee),
    };
    let [
        j::Arg {
            name: None,
            kind: j::ArgKind::Expr(f),
            ..
        },
    ] = args.as_slice()
    else {
        return not_a_function();
    };
    let j::ExprKind::Name(f) = &f.kind else {
        return not_a_function();
    };
    let Some(sig) = g.fns.get(f).filter(|_| is_lazy) else {
        return not_a_function();
    };
    if !sig.params.is_empty() || !sig.tparams.is_empty() || sig.fail.is_some() {
        return not_a_function();
    }
    if sig.ret != *t {
        let (want, got) = (t.to_string(), sig.ret.to_string());
        return refuse(
            "E201",
            yan_diag::message("E201.expected_found", &[("want", &want), ("got", &got)]),
        );
    }
    Ok(y::ItemKind::Lazy(y::Lazy {
        vis,
        path: vec![name.to_owned()],
        ty: t.core(),
        init: vec![f.clone()],
    }))
}
