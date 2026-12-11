//! `StrView` (4.5) in native code: the `Str` block it borrows, the byte offset of its first byte
//! and its length in bytes, three slots. Making, slicing and passing a view copy no byte; its
//! char positions are found from its bytes (`yan_rt::strview`).

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// A new `Str` block of the view `v`'s bytes, freed with `StrFree`.
    pub(super) fn str_view_copy(&mut self, v: &[Operand]) -> Operand {
        self.rt(RtFn::StrViewCopy, Ty::Ptr, v[..3].to_vec())
    }

    /// Lowers the std calls on `StrView`s; false for any other call.
    pub(super) fn str_view_call(
        &mut self,
        id: registry::Id,
        c: &y::Call,
        dst: Option<&Var>,
    ) -> R<bool> {
        if ![
            id::STD_TEXT_VIEW,
            id::STD_TEXT_OF_VIEW,
            id::STD_STR_SLICES_CHAR_COUNT,
            id::STD_STR_SLICES_BYTE_LEN,
            id::STD_STR_SLICES_SLICE_CLAMPED,
            id::STD_STR_SLICES_SLICE_BYTES,
            id::STD_STR_SLICES_FIND,
            id::STD_STR_SLICES_RFIND,
        ]
        .contains(&id)
        {
            return Ok(false);
        }
        let args = Self::value_args(c)?;
        let (v, s) = self.atom_any(args[0].1)?;
        let out = match (id, &s) {
            (id::STD_TEXT_VIEW, Shape::Str) => {
                let n = self.rt(RtFn::ByteLen, I64, vec![v[0].clone()]);
                vec![v[0].clone(), Operand::Int(0), n]
            }
            (id::STD_TEXT_OF_VIEW, Shape::StrView) => vec![self.str_view_copy(&v)],
            (id::STD_STR_SLICES_CHAR_COUNT, Shape::StrView) => {
                vec![self.rt(RtFn::StrViewCount, I64, v.clone())]
            }
            (id::STD_STR_SLICES_BYTE_LEN, Shape::StrView) => vec![v[2].clone()],
            // The bounds clamp to `0..=n` in chars (R286); each is then the byte offset of its
            // char, so the new view starts and ends on char boundaries.
            (id::STD_STR_SLICES_SLICE_CLAMPED, Shape::StrView) => {
                let opt = option(Shape::Scalar(I64));
                let lo = self.atom(args[1].1, &opt)?;
                let hi = self.atom(args[2].1, &opt)?;
                let n = self.rt(RtFn::StrViewCount, I64, v.clone());
                let lo = self.slice_bound(&opt, &lo, Operand::Int(0), &n);
                let hi = self.slice_bound(&opt, &hi, n.clone(), &n);
                let empty = self.scalar_op(ScalarOp::Lt, I64, vec![hi.clone(), lo.clone()]);
                let hi = self.pick(empty, lo.clone(), hi);
                let byte = |me: &mut Self, k: Operand| {
                    let mut a = v.clone();
                    a.push(k);
                    me.rt(RtFn::StrViewByte, I64, a)
                };
                let (b0, b1) = (byte(self, lo), byte(self, hi));
                let start =
                    self.scalar_op(ScalarOp::AddChecked, I64, vec![v[1].clone(), b0.clone()]);
                let len = self.scalar_op(ScalarOp::SubChecked, I64, vec![b1, b0]);
                vec![v[0].clone(), start, len]
            }
            // `a` and `b` are checked against the view's bytes, so its start moves by `a`.
            (id::STD_STR_SLICES_SLICE_BYTES, Shape::StrView) => {
                let a = self.atom_any(args[1].1)?.0.remove(0);
                let b = self.atom_any(args[2].1)?.0.remove(0);
                let mut xs = v.clone();
                xs.extend([a.clone(), b]);
                let len = self.rt(RtFn::StrViewBytes, I64, xs);
                let start = self.scalar_op(ScalarOp::AddChecked, I64, vec![v[1].clone(), a]);
                vec![v[0].clone(), start, len]
            }
            (id::STD_STR_SLICES_FIND | id::STD_STR_SLICES_RFIND, Shape::StrView) => {
                let mut a = v[..3].to_vec();
                a.push(self.atom_any(args[1].1)?.0.remove(0));
                self.find_call(id == id::STD_STR_SLICES_RFIND, a, dst);
                return Ok(true);
            }
            _ => return unsupported(format!("call of `{}`", c.path.join("."))),
        };
        if let Some(d) = dst {
            self.copy_to(&d.locals.clone(), out);
        }
        Ok(true)
    }
}
