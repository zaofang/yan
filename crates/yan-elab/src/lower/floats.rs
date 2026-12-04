//! Float rules lowering applies where a value is built: a `dict` key or `set` element never
//! holds a float (7.7, R344, [`crate::float_keys`]), and an `f32` literal reaches Yan Core in a
//! `let` of type `f32` (#2892 item 2), and `-x` on a float is IEEE `negate` (RFC 0170 D1).

use super::*;

impl Lower<'_, '_, '_> {
    /// E221 at `at` for each `dict` key or `set` element type of `t` that holds a float.
    /// Returns whether it reported one.
    pub(super) fn float_keys(&mut self, t: &Ty, at: Span) -> bool {
        let item = self.item.clone();
        crate::float_keys::check(self.g, t, at, &item, self.cx)
    }

    /// A float literal of type `f32` in argument position, bound to a temporary of that type:
    /// Yan Core literals carry no type, and the interpreter rounds a literal to binary32 where a
    /// `let` or an assignment gives it `f32`, once from its decimal value (IEEE 754 clause
    /// 5.12.2), so `0.1` is the binary32 nearest 0.1 and not the binary64 one.
    pub(super) fn f32_literal(&mut self, r: &Rhs, t: &Ty, at: Span) -> Option<Atom> {
        if *t != Ty::Fixed("f32") || !matches!(r, Rhs::Atom(Atom::Lit(Literal::Float(_), _))) {
            return None;
        }
        let n = self.fresh("t");
        self.bind(&n, false, t, r.clone(), at, at);
        Some(Atom::Name(n, at))
    }

    /// `-a` on a float of type `ty` (`f64` or `f32`): `neg_<ty>`, IEEE 754 `negate`, which
    /// reverses the sign bit and keeps every other bit, NaNs included (RFC 0170 D1). It carries no
    /// spelling mark: raising prints `neg_*` as `-a`.
    pub(super) fn float_negate(ty: &str, a: Atom, at: Span) -> y::Call {
        call(&format!("neg_{ty}"), vec![], vec![let_arg(a)], at)
    }
}
