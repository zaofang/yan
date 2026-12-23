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

    /// The key type of a dict or sorted-dict call (`std.dict.index[Str, i64]`), as Yan Core
    /// prints it: a missing-key panic shows the key as its static type says (R884, R1495).
    pub(super) fn key_type(c: &y::Call) -> R<String> {
        match c.targs.first() {
            Some(y::TArg::Type(t)) => Ok(yan_core::type_text(t)),
            _ => unsupported(format!(
                "call of `{}` without its key type",
                c.path.join(".")
            )),
        }
    }

    /// The operands of a missing-key panic for key `key` of shape `k` and static type `ty`
    /// (`MapMissing`, `SortedMissing`): the type name its payload carries (R884), then the string
    /// the runtime shows and the side code of `yan_rt::panic_text::Side::code`, as an `assert`
    /// side of that type is shown: a number's `repr`, text's content, or the type name (R1495).
    /// Emitted on the panic path only.
    pub(super) fn missing_key_operands(
        &mut self,
        key: &[Operand],
        k: &Shape,
        ty: &str,
    ) -> R<[Operand; 3]> {
        use yan_rt::panic_text::{Side, SideKind, side_kind};
        let kind = side_kind(ty);
        let shown = match kind {
            SideKind::Type => self.lit(ty),
            _ => self.show(key, k, kind == SideKind::Value)?,
        };
        Ok([self.lit(ty), shown, Operand::Int(Side::code(kind).into())])
    }
}
