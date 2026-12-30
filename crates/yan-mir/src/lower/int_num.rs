//! `abs(x)` and `float(x)` of a fixed-width integer, at the type the call names (#4567). Both
//! arms read their operand as `int` before, so an `abs[i128]` wrote one word of a two-word result
//! and `float[u64]` of 2^64 − 616 converted the signed `i64` −616. `float(x)` is IEEE 754
//! convertFromInt of every integer type (R1396, R1408). `abs(x)` is the magnitude at the operand's
//! type (#4571): an unsigned value is itself (#2946), and a signed one panics with kind `overflow`
//! at the type's minimum, which has no absolute value in the type (3.4), as in the interpreter;
//! a `bigint` is `big_call`'s (R1445) and a float `call`'s sign-bit `abs` (R1386).

use super::*;

/// The machine type of `int`, which `AbsI64` reads and writes.
const INT: IntTy = IntTy {
    bits: 64,
    signed: true,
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
                if abs && unsigned {
                    v
                } else if abs {
                    self.abs_wide(v)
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

    /// `abs` of `x`, an integer of type `t` of at most 64 bits: `x` when `t` is unsigned, else
    /// its magnitude through `int`, which holds every value of `t` and, below 64 bits, its
    /// magnitude, so only the conversion back to `t` panics.
    fn abs_narrow(&mut self, x: Operand, t: IntTy) -> Operand {
        if !t.signed {
            return x;
        }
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

    /// `abs` of the `int128` with words `v` (`hi`, `lo`): its magnitude's words, from the
    /// runtime's 128-bit `abs`, which panics `overflow` at the minimum.
    fn abs_wide(&mut self, v: Vec<Operand>) -> Vec<Operand> {
        let mut ops = vec![Operand::Int(yan_rt::wide::ABS_I128.into())];
        ops.extend(v);
        // A unary operation pads its second operand.
        ops.extend([Operand::Int(0), Operand::Int(0)]);
        let p = self.rt(RtFn::WideOp, Ty::Ptr, ops);
        self.read(&At::Words(p, 0), &time::wide("i128"))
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
