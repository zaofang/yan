//! `widen(x)` (R1266, RFC 0134 D3): `x` at the expected type, which differs from its own only where
//! a newtype stands for its base type. It lowers to `widen move x` (or `copy`) at that type.

use super::*;
use crate::package::{declared, field_vis, visible};

impl Lower<'_, '_, '_> {
    pub(super) fn widen_call(
        &mut self,
        args: &[j::Arg],
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty)> {
        let err = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err);
        let Some(xs) = self.positional(args, 1, "widen", at)? else {
            return Ok(err);
        };
        let x = xs[0];
        let (a, t) = self.atom(x, None)?;
        let Some(to) = want.filter(|w| !matches!(w, Ty::Err)).cloned() else {
            self.err("E201", at, yan_diag::message("E201.widen_no_target", &[]));
            return Ok(err);
        };
        if matches!(t, Ty::Err) {
            return Ok(err);
        }
        match self.widens(&t, &to) {
            Ok(()) => {}
            Err(None) => {
                let (s, d) = (self.ty_text(&t), self.ty_text(&to));
                let msg = yan_diag::message("E201.widen_not_newtype", &[("s", &s), ("d", &d)]);
                self.err("E201", at, msg);
                self.str_index_int_note(&t, &to);
                return Ok(err);
            }
            Err(Some(n)) => {
                let msg = yan_diag::message("E201.widen_hidden_value", &[("n", &n)]);
                self.err("E201", at, msg);
                return Ok(err);
            }
        }
        let a = match a {
            Atom::Name(..) => a,
            a => {
                let n = self.fresh("t");
                self.bind(&n, false, &t, Rhs::Atom(a), x.span, x.span);
                Atom::Name(n, x.span)
            }
        };
        let Atom::Name(root, root_span) = a.clone() else {
            unreachable!("bound above")
        };
        let r = match self.consume(Rhs::Atom(a), &t, x.span) {
            Rhs::Move(place) => Rhs::Widen { copy: false, place },
            Rhs::Copy(place) => Rhs::Widen { copy: true, place },
            _ => Rhs::Widen {
                copy: true,
                place: Place {
                    root,
                    root_span,
                    projs: Vec::new(),
                },
            },
        };
        Ok((r, to))
    }

    /// Whether a `from` widens to `to`: `Err(None)` when they differ somewhere other than a newtype
    /// standing for its base, `Err(Some(n))` when newtype `n` must be unwrapped where its `value` is
    /// not visible (R1163).
    pub(super) fn widens(&self, from: &Ty, to: &Ty) -> Result<(), Option<String>> {
        if from == to {
            return Ok(());
        }
        let all = |a: &[Ty], b: &[Ty]| {
            if a.len() != b.len() {
                return Err(None);
            }
            a.iter().zip(b).try_for_each(|(a, b)| self.widens(a, b))
        };
        match (from, to) {
            (Ty::List(a), Ty::List(b))
            | (Ty::Set(a), Ty::Set(b))
            | (Ty::Option(a), Ty::Option(b)) => self.widens(a, b),
            (Ty::Dict(k, v), Ty::Dict(k2, v2)) | (Ty::Result(k, v), Ty::Result(k2, v2)) => {
                self.widens(k, k2)?;
                self.widens(v, v2)
            }
            (Ty::Tuple(a), Ty::Tuple(b)) => all(a, b),
            (Ty::Coll(c, a), Ty::Coll(c2, b)) if c == c2 => all(a, b),
            (Ty::Inst(n, a), Ty::Inst(n2, b)) if n == n2 => all(a, b),
            (Ty::Data(n), _) => {
                let base = self.newtype_base(n).ok_or(None)?;
                if !self.value_visible(n) {
                    return Err(Some(n.clone()));
                }
                self.widens(&base, to)
            }
            _ => Err(None),
        }
    }

    /// On an E201 just reported at `at`, a fix that wraps the value in `widen(...)` where `got`
    /// widens to `want` (RFC 0134 D3), and the `StrIndex` note of RFC 0175 D7.
    pub(super) fn widen_fix(&mut self, got: &Ty, want: &Ty, at: Span) {
        self.str_index_int_note(got, want);
        if self.widens(got, want).is_err() {
            return;
        }
        // The fix wraps the whole value: a call's span is its callee's (#3414).
        let at = crate::accuracy::whole_call(self.cx.src, at).unwrap_or(at);
        if let Some(text) = span_text(self.cx.src, at) {
            let title = yan_diag::message("E201.widen_fix", &[]);
            self.cx
                .fix(Applicability::Auto, &title, at, &format!("widen({text})"));
        }
    }

    /// The base type of `n` when it is a newtype.
    fn newtype_base(&self, n: &str) -> Option<Ty> {
        if !self.g.newtypes.contains(n) {
            return None;
        }
        match self.g.records.get(n)?.as_slice() {
            [f] => Some(f.ty.clone()),
            _ => None,
        }
    }

    /// Whether the `value` of newtype `n` is visible here (R1163).
    fn value_visible(&self, n: &str) -> bool {
        let Some([f]) = self.g.records.get(n).map(Vec::as_slice) else {
            return false;
        };
        let mut d = declared(&self.cx.links.homes, n, self.g.std_records.contains(n));
        d.newtype = true;
        let from = self.cx.links.body_home(&self.item, self.cx.std);
        visible(field_vis(f.vis, &d), &d.home, &from)
    }
}
