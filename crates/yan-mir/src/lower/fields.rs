//! Checks that panic with the named operand fields of R796.

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// `cond` or a panic of `kind` carrying `fields`.
    pub(super) fn check_fields(
        &mut self,
        cond: Operand,
        kind: &'static str,
        fields: Vec<(Operand, Operand)>,
    ) {
        self.check_text(cond, kind, fields, None);
    }

    /// As [`Self::check_fields`], with the panic message `msg` in place of the site's text.
    pub(super) fn check_text(
        &mut self,
        cond: Operand,
        kind: &'static str,
        fields: Vec<(Operand, Operand)>,
        msg: Option<Operand>,
    ) {
        let (ok, bad) = self.branch(cond);
        self.cur = bad;
        self.finish(Term::PanicFields { kind, fields, msg });
        self.cur = ok;
    }

    /// An integer, float or bool atom's value; other types are left out of a panic (R796).
    pub(super) fn scalar_field(&mut self, a: &y::Atom) -> Option<Operand> {
        match self.atom_any(a).ok()? {
            (v, Shape::Scalar(Ty::Int(_) | Ty::F64 | Ty::Bool)) if v.len() == 1 => {
                v.into_iter().next()
            }
            _ => None,
        }
    }
}
