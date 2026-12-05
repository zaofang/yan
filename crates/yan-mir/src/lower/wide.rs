//! `int128` and `uint128` operators in native code (#2935 item 3): a 128-bit value is the two
//! words `hi`, `lo` ([`time::wide`]), and each `<op>_i128` or `<op>_u128` intrinsic is one call
//! of `yan_rt::wide`, which holds the operation table and panics as the interpreter does.

use super::*;
use yan_rt::wide::Out;

impl<'a, 'm> Fn<'a, 'm> {
    /// Operand `a` of a 128-bit operation as its words `hi`, `lo`: a 128-bit value or literal
    /// as it is, and an integer of another type, such as a shift amount, extended by its sign.
    fn wide_words(&mut self, a: &y::Atom, wide: &Shape) -> R<Vec<Operand>> {
        if let y::Atom::Lit(..) = a {
            return self.atom(a, wide);
        }
        let (v, s) = self.atom_any(a)?;
        let Shape::Scalar(Ty::Int(t)) = s else {
            return Ok(v);
        };
        let x = v[0].clone();
        if !t.signed && t.bits == 64 {
            return Ok(vec![Operand::Int(0), x]);
        }
        let x = if t.bits == 64 {
            x
        } else {
            let d = self.local(I64);
            self.emit(Inst::Scalar {
                dst: Some(d),
                op: ScalarOp::WrapAs(IntTy {
                    bits: 64,
                    signed: true,
                }),
                ty: Ty::Int(t),
                args: vec![x],
            });
            Operand::Local(d)
        };
        let sign = self.scalar_op(ScalarOp::Shr, I64, vec![x.clone(), Operand::Int(63)]);
        Ok(vec![sign, x])
    }

    /// Lowers `<op>_i128` and `<op>_u128`; false for any other call.
    pub(super) fn wide_call(&mut self, name: &str, c: &y::Call, dst: Option<Var>) -> R<bool> {
        let Some((code, out)) = yan_rt::wide::op_of(name) else {
            return Ok(false);
        };
        let shape = time::wide(&name[name.len() - 4..]);
        let mut ops = vec![Operand::Int(code.into())];
        for (_, a) in Self::value_args(c)? {
            ops.extend(self.wide_words(a, &shape)?);
        }
        // A unary operation pads its second operand.
        while ops.len() < 5 {
            ops.push(Operand::Int(0));
        }
        let p = self.rt(RtFn::WideOp, Ty::Ptr, ops);
        let Some(d) = dst else {
            return Ok(true);
        };
        let value = match out {
            Out::Wide => self.read(&At::Mem(p, 0), &shape),
            Out::Count => self.read(&At::Mem(p, 1), &Shape::Scalar(I64)),
            Out::Bool => {
                let lo = self.read(&At::Mem(p, 1), &Shape::Scalar(I64)).remove(0);
                vec![self.scalar_op(ScalarOp::Ne, I64, vec![lo, Operand::Int(0)])]
            }
        };
        self.copy_to(&d.locals, value);
        Ok(true)
    }
}
