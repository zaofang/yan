//! Whether a function value can stand where a function type is expected: the one comparison of
//! two function types in Yan Core. The kinds are related by subtyping, `par` below plain below
//! `once` (R815); a function type's `uses` is covariant too, so a value whose type names a
//! capability stands only where the expected type names it as well, since a call passes what the
//! callee's type names and no more (7.2, RFC 0229). Parameters are contravariant and the result
//! covariant, at any depth.

use super::Cx;
use super::body_caps::called;
use yan_core::ast::{Closure, FnType, Name, Param, Type};
use yan_diag::Span;

/// Where a value of type `got` cannot stand for `want` by the `once` kind (R815), the E328
/// message key: plain is below `once`, a function type's parameters are contravariant and its
/// result covariant, at any depth. `None` where it fits, or where either is not a function type.
fn once_misfit(want: &Type, got: &Type) -> Option<&'static str> {
    let (Type::Fn(w), Type::Fn(g)) = (want, got) else {
        return None;
    };
    if g.once && !w.once {
        return Some("E328.once_where_plain");
    }
    let nested = (w.params.iter().zip(&g.params))
        .any(|((_, wp), (_, gp))| once_misfit(gp, wp).is_some())
        || once_misfit(&w.ret, &g.ret).is_some();
    nested.then_some("E328.once_nested")
}

/// Where a value of type `got` cannot stand for `want` by `uses` (RFC 0229 D1), a capability
/// `got` names that `want` does not, and whether it is met through a parameter or the result
/// rather than at the top. `uses none` and no `uses` name none. `top` is false for a closure
/// literal, whose own `uses` is what it captures, checked at its callee as a capture (R1025).
fn uses_misfit(want: &Type, got: &Type, top: bool) -> Option<(Name, bool)> {
    let (Type::Fn(w), Type::Fn(g)) = (want, got) else {
        return None;
    };
    if top && let Some(cap) = called(g).iter().find(|c| !called(w).contains(c)) {
        return Some((cap.clone(), false));
    }
    let param =
        (w.params.iter().zip(&g.params)).find_map(|((_, wp), (_, gp))| uses_misfit(gp, wp, true));
    let nested = param.or_else(|| uses_misfit(&w.ret, &g.ret, true));
    nested.map(|(cap, _)| (cap, true))
}

/// The function type a closure literal declares, for the comparisons of this module.
fn closure_ty(c: &Closure) -> Type {
    Type::Fn(FnType {
        par: false,
        once: c.once,
        params: c
            .params
            .iter()
            .filter_map(|p| match p {
                Param::Value { conv, ty, .. } => Some((*conv, ty.clone())),
                Param::Cap { .. } => None,
            })
            .collect(),
        ret: Box::new(c.ret.clone()),
        uses: c.uses.clone(),
        fail: c.fail.clone().map(Box::new),
    })
}

impl Cx<'_, '_> {
    /// E328 where the function value `n`, of type `got`, is bound, passed or returned where a
    /// function type `want` of another kind is expected (R815); else E201 where its type names a
    /// capability in `uses` that `want` does not, at the top or through a parameter or the
    /// result (RFC 0229 D1): a caller of `want` passes only what `want` names (7.2).
    pub(super) fn fn_value_fits(&mut self, want: &Type, got: &Type, n: &str, at: Span) {
        if let Some(key) = once_misfit(want, got) {
            self.err("E328", at, yan_diag::message(key, &[("n", n)]));
        } else if let Some((cap, nested)) = uses_misfit(want, got, true) {
            let key = if nested {
                "E201.uses_nested"
            } else {
                "E201.uses_where_unnamed"
            };
            let msg = yan_diag::message(key, &[("n", n), ("cap", &cap.to_string())]);
            self.err("E201", at, msg);
        }
    }

    /// As [`Cx::fn_value_fits`] for a closure literal bound where `want` is expected: its own
    /// `uses` is what it captures, checked as a capture where it goes (R1025, RFC 0229 D2), so
    /// only its parameters and result are compared by `uses`.
    pub(super) fn fn_literal_fits(&mut self, want: &Type, c: &Closure, at: Span) {
        let got = closure_ty(c);
        if let Some(key) = once_misfit(want, &got) {
            let key = match key {
                "E328.once_where_plain" => "E328.once_literal_where_plain",
                _ => "E328.once_literal_nested",
            };
            self.err("E328", at, yan_diag::message(key, &[]));
        } else if let Some((cap, _)) = uses_misfit(want, &got, false) {
            let msg = yan_diag::message("E201.uses_literal_nested", &[("cap", &cap.to_string())]);
            self.err("E201", at, msg);
        }
    }
}
