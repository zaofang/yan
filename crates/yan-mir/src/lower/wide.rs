//! `int128` and `uint128` operators in native code (#2935 item 3): a 128-bit value is the two
//! words `hi`, `lo` ([`time::wide`]), and each `<op>_i128` or `<op>_u128` intrinsic is one call
//! of `yan_rt::wide`, which holds the operation table and panics as the interpreter does;
//! `float(x)` and `trunc_as[T](x)` on them are its two conversion calls (#2911).

use super::*;
use yan_rt::wide::Out;

/// `int`'s machine type, which needs no narrowing.
const I64_TY: IntTy = IntTy {
    bits: 64,
    signed: true,
};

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

    /// `to_f64_<128>` and `trunc_f64_<128>`, `float(x)` and `trunc_as[T](x)` between `float` and
    /// a 128-bit integer type (R1396, R1397); false for any other call.
    fn wide_float(&mut self, name: &str, c: &y::Call, dst: Option<Var>) -> R<bool> {
        let (op, ty) = match name.rsplit_once('_') {
            Some((op @ ("to_f64" | "trunc_f64"), ty @ ("i128" | "u128"))) => (op, ty),
            _ => return Ok(false),
        };
        let unsigned = Operand::Int(i128::from(ty == "u128"));
        let shape = time::wide(ty);
        let [(_, a)] = Self::value_args(c)?[..] else {
            return unsupported(format!("call of `{name}` with these arguments"));
        };
        let value = if op == "to_f64" {
            let mut ops = vec![unsigned];
            ops.extend(self.wide_words(a, &shape)?);
            vec![self.rt(RtFn::WideToF64, Ty::F64, ops)]
        } else {
            let f = self.scalar1(a)?;
            let p = self.rt(RtFn::WideTruncF64, Ty::Ptr, vec![unsigned, f]);
            self.read(&At::Words(p, 0), &shape)
        };
        if let Some(d) = dst {
            self.copy_to(&d.locals, value);
        }
        Ok(true)
    }

    /// `wrap_as`, `sat_as` and `checked_as` to or from an `int128` or `uint128` (#2940 item 1):
    /// the source as its 128-bit words, converted by `yan_rt::wide::conv`, and the result read
    /// back at the target type; false for any other call.
    fn wide_conv(&mut self, name: &str, c: &y::Call, dst: Option<Var>) -> R<bool> {
        let Some(code) = yan_rt::wide::conv_of(name) else {
            return Ok(false);
        };
        let [(_, a)] = Self::value_args(c)?[..] else {
            return unsupported(format!("call of `{name}` with these arguments"));
        };
        let to = name.rsplit_once('_').map_or("", |(_, t)| t);
        let ops = self.wide_words(a, &time::wide("i128"))?;
        let mut args = vec![Operand::Int(code.into())];
        args.extend(ops);
        let p = self.rt(RtFn::WideConv, Ty::Ptr, args);
        let Some(d) = dst else {
            return Ok(true);
        };
        let value = if matches!(to, "i128" | "u128") {
            self.read(&At::Words(p, 0), &time::wide(to))
        } else {
            // The low word holds the result, which fits the target: narrowing it is exact.
            let lo = self.read(&At::Words(p, 1), &Shape::Scalar(I64)).remove(0);
            match d.shape {
                Shape::Scalar(Ty::Int(t)) if t != I64_TY => {
                    let n = self.local(Ty::Int(t));
                    self.emit(Inst::Scalar {
                        dst: Some(n),
                        op: ScalarOp::WrapAs(t),
                        ty: I64,
                        args: vec![lo],
                    });
                    vec![Operand::Local(n)]
                }
                _ => vec![lo],
            }
        };
        self.copy_to(&d.locals, value);
        Ok(true)
    }

    /// Lowers `<op>_i128` and `<op>_u128`; false for any other call.
    pub(super) fn wide_call(&mut self, name: &str, c: &y::Call, dst: Option<Var>) -> R<bool> {
        if self.wide_float(name, c, dst.clone())? || self.wide_conv(name, c, dst.clone())? {
            return Ok(true);
        }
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
            Out::Wide => self.read(&At::Words(p, 0), &shape),
            Out::Count => self.read(&At::Words(p, 1), &Shape::Scalar(I64)),
            Out::Bool => {
                let lo = self.read(&At::Words(p, 1), &Shape::Scalar(I64)).remove(0);
                vec![self.scalar_op(ScalarOp::Ne, I64, vec![lo, Operand::Int(0)])]
            }
        };
        self.copy_to(&d.locals, value);
        Ok(true)
    }
}
