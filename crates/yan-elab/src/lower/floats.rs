//! Float rules lowering applies where a value is built: a `dict` key or `set` element never
//! holds a float (7.7, R344, [`crate::float_keys`]), and `-x` on a float is IEEE `negate`
//! (RFC 0170 D1). An `f32` literal reaches Yan Core in a `let` of type `f32` (#2892 item 2;
//! `typed_literal` in `scalar.rs`).

use super::*;

impl Lower<'_, '_, '_> {
    /// E221 at `at` for each `dict` key or `set` element type of `t` that holds a float.
    /// Returns whether it reported one.
    pub(super) fn float_keys(&mut self, t: &Ty, at: Span) -> bool {
        let item = self.item.clone();
        crate::float_keys::check(self.g, t, at, &item, self.cx)
    }

    /// `-a` on a float of type `ty` (`f64` or `f32`): `neg_<ty>`, IEEE 754 `negate`, which
    /// reverses the sign bit and keeps every other bit, NaNs included (RFC 0170 D1). It carries no
    /// spelling mark: raising prints `neg_*` as `-a`.
    pub(super) fn float_negate(ty: &str, a: Atom, at: Span) -> y::Call {
        call(&format!("neg_{ty}"), vec![], vec![let_arg(a)], at)
    }
}
