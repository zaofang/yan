//! `abs(x)` and `float(x)` of a fixed-width integer, at the type the call names (#4567). Both
//! arms read their operand as `int` before, so an `abs[i128]` wrote one word of a two-word result
//! and `float[u64]` of 2^64 − 616 converted the signed `i64` −616. `float(x)` is IEEE 754
//! convertFromInt of every integer type (R1396, R1408). `abs(x)` is the interpreter's: the value
//! as an `int`, its magnitude, and the result at the operand's type, each step panicking with
//! kind `overflow` when the value does not fit (`checked_as`, R1112); a `bigint` is `big_call`'s
//! (R1445) and a float `call`'s sign-bit `abs` (R1386).

use super::*;

/// The machine type of `int`, which `AbsI64` reads and writes.
const INT: IntTy = IntTy {
    bits: 64,
    signed: true,
};

/// The type of a 128-bit value's `lo` word.
const LO: IntTy = IntTy {
    bits: 64,
    signed: false,
};

impl Fn<'_, '_> {
    /// Lowers `abs` or `float` of a fixed-width integer; false for any other call or operand.
    pub(super) fn int_num_call(
        &mut self,
        id: registry::Id,
        c: &y::Call,
        dst: Option<&Var>,
    ) -> R<bool> {
        if ![id::STD_PRELUDE_ABS, id::STD_PRELUDE_FLOAT].contains(&id) {
            return Ok(false);
        }
        let [(_, a)] = Self::value_args(c)?[..] else {
            return Ok(false);
        };
        let (v, s) = self.atom_any(a)?;
        let value = match (&s, id == id::STD_PRELUDE_ABS) {
            (Shape::Scalar(Ty::Int(t)), true) => vec![self.abs_narrow(v[0].clone(), *t)],
            (Shape::Scalar(Ty::Int(t)), false) => vec![self.int_to_f64(v[0].clone(), *t)],
            (Shape::Rec(n, _), abs) if matches!(n.as_str(), "i128" | "u128") => {
                let unsigned = n == "u128";
                if abs {
                    self.abs_wide(v, unsigned)
                } else {
                    let mut ops = vec![Operand::Int(i128::from(unsigned))];
                    ops.extend(v);
                    vec![self.rt(RtFn::WideToF64, Ty::F64, ops)]
                }
            }
            _ => return Ok(false),
        };
        if let Some(d) = dst {
            self.copy_to(&d.locals.clone(), value);
        }
        Ok(true)
    }

    /// `x` of type `t` as a float, rounded once, ties to even.
    fn int_to_f64(&mut self, x: Operand, t: IntTy) -> Operand {
        if t == INT {
            return self.rt(RtFn::IntToF64, Ty::F64, vec![x]);
        }
        self.convert(ScalarOp::ToF64, Ty::Int(t), Ty::F64, x)
    }

    /// `abs` of `x`, an integer of type `t` of at most 64 bits.
    fn abs_narrow(&mut self, x: Operand, t: IntTy) -> Operand {
        let x = if t == INT {
            x
        } else {
            self.convert(ScalarOp::CheckedAs(INT), Ty::Int(t), Ty::Int(INT), x)
        };
        let m = self.rt(RtFn::AbsI64, Ty::Int(INT), vec![x]);
        if t == INT {
            return m;
        }
        self.convert(ScalarOp::CheckedAs(t), Ty::Int(INT), Ty::Int(t), m)
    }

    /// `abs` of the 128-bit value with words `v` (`hi`, `lo`): its `checked_as[int]`, that
    /// magnitude, and the magnitude's words, `hi` zero since it is not negative.
    fn abs_wide(&mut self, v: Vec<Operand>, unsigned: bool) -> Vec<Operand> {
        let from = if unsigned { "u128" } else { "i128" };
        let code =
            yan_rt::wide::conv_of(&format!("checked_as_{from}_i64")).expect("a 128-bit conversion");
        let mut ops = vec![Operand::Int(code.into())];
        ops.extend(v);
        let p = self.rt(RtFn::WideConv, Ty::Ptr, ops);
        let x = self
            .read(&At::Mem(p, 1), &Shape::Scalar(Ty::Int(INT)))
            .remove(0);
        let m = self.rt(RtFn::AbsI64, Ty::Int(INT), vec![x]);
        let lo = self.convert(ScalarOp::WrapAs(LO), Ty::Int(INT), Ty::Int(LO), m);
        vec![Operand::Int(0), lo]
    }

    /// `op` of `x`, of type `from`, into a new local of type `to`.
    fn convert(&mut self, op: ScalarOp, from: Ty, to: Ty, x: Operand) -> Operand {
        let d = self.local(to);
        self.emit(Inst::Scalar {
            dst: Some(d),
            op,
            ty: from,
            args: vec![x],
        });
        Operand::Local(d)
    }
}
