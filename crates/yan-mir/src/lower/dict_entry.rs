//! The value that a dict or a sorted dict holds under a key, where it is: `m[key k: K]` (RFC 0280), and what
//! `std.dict.index` copies.

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// The value under `k` in the dict of shape `s` at `at`, or the panic of `index` for a key that it lacks (R884).
    /// `m` is the dict where a name holds it.
    pub(super) fn entry_at(
        &mut self,
        m: Option<&y::Atom>,
        (at, s): (&At, &Shape),
        k: &y::Atom,
        ty: &str,
    ) -> R<(At, Shape)> {
        let dict = self.read(at, s);
        if let Shape::Map(ks, e) = s {
            return Ok((self.dict_entry(m, &dict[0], (k, ks), ty)?, (**e).clone()));
        }
        let Some((ks, Some(e))) = sorted::kinds(s) else {
            return unsupported("an entry of what is no dict");
        };
        let key = self.atom(k, &ks)?;
        let at = self.sorted_entry(&dict[0], &key, &ks, ty)?;
        Ok((self.elem_at(dict[1].clone(), at, &e), e))
    }

    /// The value under `k` in the block `map` of a dict.
    pub(super) fn dict_entry(
        &mut self,
        m: Option<&y::Atom>,
        map: &Operand,
        (k, ks): (&y::Atom, &Shape),
        ty: &str,
    ) -> R<At> {
        let key = self.key_of(k, ks)?;
        let p = self.entry_of(m, k, map, &key);
        let none = self.scalar_op(ScalarOp::Eq, I64, vec![p.clone(), Operand::Int(0)]);
        let (missing, present) = self.branch(none);
        self.cur = missing;
        // The runtime panics showing the key as its static type says (R884); the term is not reached.
        let key = self.key_made(k, key);
        let buf = self.key_buf(key.clone());
        let [ty, shown, code] = self.missing_key_operands(&key, ks, ty)?;
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::MapMissing,
            args: vec![map.clone(), buf, ty, shown, code],
        });
        self.finish(Term::Panic("bounds"));
        self.cur = present;
        Ok(At::Words(p, 0))
    }

    /// `exclusive_check[K](a, b)`, whose sides are keys of a dict or a sorted dict. Floats are one
    /// key where a sorted dict finds them equal, so a NaN with a NaN, which `==` denies.
    pub(super) fn keys_apart(&mut self, c: &y::Call) -> R<()> {
        let [(_, a), (_, b)] = Self::value_args(c)?[..] else {
            return unsupported("an `exclusive_check` of other than two keys");
        };
        let (x, s, y, _) = self.atom_pair(a, b, self.targ(c)?)?;
        let same = match s {
            Shape::Scalar(Ty::Int(_) | Ty::Bool) | Shape::Str => self.eq_value(&s, &x, &y)?,
            _ => {
                let order = self.cmp_value(&s, &x, &y)?;
                self.scalar_op(ScalarOp::Eq, I64, vec![order, Operand::Int(0)])
            }
        };
        self.emit(Inst::Scalar {
            dst: None,
            op: ScalarOp::Exclusive,
            ty: Ty::Bool,
            args: vec![same, Operand::Bool(true)],
        });
        Ok(())
    }
}
