//! Scalar intrinsics on `i128` values, as native code computes them in 64-bit registers.

use crate::{Stop, Val, unsupported};
use yan_mir::{IntTy, ScalarOp, Ty};
use yan_rt::panic_text::{self as text, Arith};

pub fn wrap(t: IntTy, v: i128) -> i128 {
    let mask = (1i128 << t.bits) - 1;
    let u = v & mask;
    if t.signed && u >> (t.bits - 1) & 1 == 1 {
        u - (1i128 << t.bits)
    } else {
        u
    }
}

fn in_range(t: IntTy, v: i128) -> Result<i128, Stop> {
    let (lo, hi) = t.range();
    if (lo..=hi).contains(&v) {
        Ok(v)
    } else {
        Err(Stop::panic("overflow"))
    }
}

/// `v`, the result of `op` on `a` and `b`, when it is in the range of `t`, else an `overflow`
/// panic that names them, as native code reports it (R796).
fn result_in_range(t: IntTy, op: Arith, a: i128, b: i128, v: i128) -> Result<i128, Stop> {
    in_range(t, v).map_err(|_| {
        let ty = format!("{}{}", if t.signed { 'i' } else { 'u' }, t.bits);
        Stop::panic_with("overflow", text::overflow(op, a, b, &ty))
    })
}

fn pattern(t: IntTy, v: i128) -> u128 {
    (v & ((1i128 << t.bits) - 1)) as u128
}

pub fn scalar(op: ScalarOp, ty: Ty, a: &[Val]) -> Result<Val, Stop> {
    use ScalarOp::*;
    let x = a.first().copied().unwrap_or(Val::U);
    let y = a.get(1).copied().unwrap_or(Val::U);
    let (xi, yi) = (x.int(), y.int());
    Ok(match (op, ty) {
        (Exclusive, _) => {
            let same = if ty == Ty::F64 {
                x.float() == y.float()
            } else {
                xi == yi
            };
            if same {
                return Err(Stop::panic("exclusivity"));
            }
            Val::U
        }
        (CtSelect, _) => {
            if x.truth() {
                y
            } else {
                a[2]
            }
        }
        (CtEq, _) => Val::B(xi == yi),
        (CtLt, _) => Val::B(xi < yi),
        (Not, Ty::Bool) => Val::B(!x.truth()),
        (Not, Ty::Int(t)) => Val::I(wrap(t, !xi)),
        (And, Ty::Bool) => Val::B(x.truth() & y.truth()),
        (Or, Ty::Bool) => Val::B(x.truth() | y.truth()),
        (Xor, Ty::Bool) => Val::B(x.truth() ^ y.truth()),
        (WrapAs(to), Ty::Int(_)) => Val::I(wrap(to, xi)),
        (SatAs(to), Ty::Int(_)) => {
            let (lo, hi) = to.range();
            Val::I(xi.clamp(lo, hi))
        }
        (CheckedAs(to), Ty::Int(_)) => Val::I(in_range(to, xi)?),
        (ToF64, Ty::Int(_)) => Val::F(yan_rt::num::f64_of_int(xi)),
        (TruncF64(to), Ty::F64) => {
            let (lo, hi) = to.range();
            Val::I(
                yan_rt::num::trunc_in(x.float(), lo, hi)
                    .ok_or(Stop::panic(yan_rt::num::FLOAT_TO_INT))?,
            )
        }
        (And, _) => Val::I(xi & yi),
        (Or, _) => Val::I(xi | yi),
        (Xor, _) => Val::I(xi ^ yi),
        // IEEE `negate`: the sign bit only, NaNs included (RFC 0170 D1).
        (Neg, Ty::F64) => Val::F(yan_rt::nan::neg(x.float())),
        (Add, Ty::F64) => Val::F(yan_rt::nan::add(x.float(), y.float())),
        (Sub, Ty::F64) => Val::F(yan_rt::nan::sub(x.float(), y.float())),
        (Mul, Ty::F64) => Val::F(yan_rt::nan::mul(x.float(), y.float())),
        (Div, Ty::F64) => Val::F(yan_rt::nan::div(x.float(), y.float())),
        (Eq | Ne | Lt | Le | Gt | Ge, Ty::F64) => {
            let (p, q) = (x.float(), y.float());
            Val::B(match op {
                Eq => p == q,
                Ne => p != q,
                Lt => p < q,
                Le => p <= q,
                Gt => p > q,
                _ => p >= q,
            })
        }
        (Eq | Ne | Lt | Le | Gt | Ge, _) => Val::B({
            // The operands' bits at `ty`, as a register compare reads them: a negative word is
            // above every length when `ty` is unsigned.
            let (xi, yi) = match ty {
                Ty::Int(t) => (wrap(t, xi), wrap(t, yi)),
                _ => (xi, yi),
            };
            match op {
                Eq => xi == yi,
                Ne => xi != yi,
                Lt => xi < yi,
                Le => xi <= yi,
                Gt => xi > yi,
                _ => xi >= yi,
            }
        }),
        (Add | Sub | Mul, Ty::Int(t)) => Val::I(wrap(
            t,
            match op {
                Add => xi.wrapping_add(yi),
                Sub => xi.wrapping_sub(yi),
                _ => xi.wrapping_mul(yi),
            },
        )),
        (Div, Ty::Int(t)) if t.bits > 32 => Val::F(yan_rt::num::div_i128(xi, yi)),
        (Div, Ty::Int(_)) => Val::F(yan_rt::nan::div(xi as f64, yi as f64)),
        (AddChecked | SubChecked | MulChecked, Ty::Int(t)) => {
            let (arith, v) = match op {
                AddChecked => (Arith::Add, xi + yi),
                SubChecked => (Arith::Sub, xi - yi),
                _ => (Arith::Mul, xi * yi),
            };
            Val::I(result_in_range(t, arith, xi, yi, v)?)
        }
        (FloorDiv | Mod, Ty::Int(t)) => {
            let arith = if op == FloorDiv {
                Arith::FloorDiv
            } else {
                Arith::Mod
            };
            if yi == 0 {
                return Err(Stop::panic_with("div_zero", text::div_zero(arith, xi)));
            }
            let (mut q, mut r) = (xi / yi, xi % yi);
            if r != 0 && (r < 0) != (yi < 0) {
                q -= 1;
                r += yi;
            }
            let v = if op == FloorDiv { q } else { r };
            Val::I(result_in_range(t, Arith::FloorDiv, xi, yi, v)?)
        }
        (Shl | Shr | WrappingShl, Ty::Int(t)) => {
            if !(0..i128::from(t.bits)).contains(&yi) {
                return Err(Stop::panic("overflow"));
            }
            match op {
                Shr => Val::I(xi >> yi),
                WrappingShl => Val::I(wrap(t, xi << yi)),
                _ => Val::I(in_range(t, xi << yi)?),
            }
        }
        (RotateLeft | RotateRight, Ty::Int(t)) => {
            let w = u32::from(t.bits);
            let k = yi.rem_euclid(i128::from(w)) as u32;
            let k = if op == RotateRight { (w - k) % w } else { k };
            let p = pattern(t, xi);
            let r = if k == 0 {
                p
            } else {
                (p << k | p >> (w - k)) & ((1u128 << w) - 1)
            };
            Val::I(wrap(t, r as i128))
        }
        (
            CountOnes | CountZeros | LeadingZeros | TrailingZeros | BitWidth | SwapBytes
            | ReverseBits | IsPowerOfTwo,
            Ty::Int(t),
        ) => {
            let (w, p) = (u32::from(t.bits), pattern(t, xi));
            let pad = 128 - w;
            match op {
                CountOnes => Val::I(i128::from(p.count_ones())),
                CountZeros => Val::I(i128::from(w - p.count_ones())),
                LeadingZeros => Val::I(i128::from(p.leading_zeros() - pad)),
                TrailingZeros => Val::I(i128::from(if p == 0 { w } else { p.trailing_zeros() })),
                BitWidth => Val::I(i128::from(128 - p.leading_zeros())),
                SwapBytes => Val::I(wrap(t, (p.swap_bytes() >> pad) as i128)),
                ReverseBits => Val::I(wrap(t, (p.reverse_bits() >> pad) as i128)),
                _ => Val::B(xi > 0 && p & (p - 1) == 0),
            }
        }
        _ => return unsupported(format!("scalar {op:?} on {ty:?}")),
    })
}

/// The word an atomic `op` leaves at its address, given the `old` word and its operand words;
/// `None` when it leaves the word alone. Integer read-modify-writes wrap to the width of `ty`.
pub fn atomic_new(op: yan_mir::AtomicOp, ty: Ty, old: u64, a: &[u64]) -> Option<u64> {
    use yan_mir::AtomicOp::*;
    let Ty::Int(it) = ty else {
        return match op {
            Load => None,
            Store | Swap => Some(a[0]),
            Cas => (old == a[0]).then_some(a[1]),
            And => Some(old & a[0]),
            Or => Some(old | a[0]),
            Xor => Some(old ^ a[0]),
            Add | Sub | Max | Min => unreachable!("not lowered for a bool"),
        };
    };
    let as_int = |w: u64| decode_int(it, w);
    let (x, y) = (as_int(old), a.first().map_or(0, |w| as_int(*w)));
    let r = match op {
        Load => return None,
        Store | Swap => y,
        Cas => return (old == a[0]).then_some(a[1]),
        Add => wrap(it, x + y),
        Sub => wrap(it, x - y),
        And => x & y,
        Or => x | y,
        Xor => x ^ y,
        Max => x.max(y),
        Min => x.min(y),
    };
    Some(r as u64)
}

fn decode_int(t: IntTy, w: u64) -> i128 {
    if t.signed {
        i128::from(w as i64)
    } else {
        i128::from(w)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const U64: Ty = Ty::Int(IntTy {
        bits: 64,
        signed: false,
    });

    #[test]
    fn an_unsigned_compare_reads_a_negative_word_as_large() {
        let lt = |x, y| scalar(ScalarOp::Lt, U64, &[Val::I(x), Val::I(y)]).unwrap();
        assert!(matches!(lt(-1, 2), Val::B(false)));
        assert!(matches!(lt(1, 2), Val::B(true)));
        let signed = scalar(
            ScalarOp::Lt,
            Ty::Int(IntTy {
                bits: 64,
                signed: true,
            }),
            &[Val::I(-1), Val::I(2)],
        );
        assert!(matches!(signed.unwrap(), Val::B(true)));
    }
}
