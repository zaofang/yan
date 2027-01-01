//! Nearest-rounded `std.math` kernels called by index; the order is `yan_rt::math::MATH1`/`MATH2`.

use crate::Operand;
use yan_core::ast as y;
use yan_std::registry::Id;
use yan_std::registry::id::*;

pub(super) static MATH1: &[Id] = &[
    STD_MATH_EXP,
    STD_MATH_EXP2,
    STD_MATH_EXP10,
    STD_MATH_EXPM1,
    STD_MATH_EXP2M1,
    STD_MATH_EXP10M1,
    STD_MATH_LOG,
    STD_MATH_LOG2,
    STD_MATH_LOG10,
    STD_MATH_LOG1P,
    STD_MATH_LOG2P1,
    STD_MATH_LOG10P1,
    STD_MATH_CBRT,
    STD_MATH_RSQRT,
    STD_MATH_SIN,
    STD_MATH_COS,
    STD_MATH_TAN,
    STD_MATH_SINPI,
    STD_MATH_COSPI,
    STD_MATH_TANPI,
    STD_MATH_ASIN,
    STD_MATH_ACOS,
    STD_MATH_ATAN,
    STD_MATH_ASINPI,
    STD_MATH_ACOSPI,
    STD_MATH_ATANPI,
    STD_MATH_SINH,
    STD_MATH_COSH,
    STD_MATH_TANH,
    STD_MATH_ASINH,
    STD_MATH_ACOSH,
    STD_MATH_ATANH,
    STD_MATH_ERF,
    STD_MATH_ERFC,
    STD_MATH_LGAMMA,
    STD_MATH_TGAMMA,
    STD_MATH_SQRT,
];

pub(super) static MATH2: &[Id] = &[
    STD_MATH_POWR,
    STD_MATH_HYPOT,
    STD_MATH_ATAN2,
    STD_MATH_ATAN2PI,
    STD_MATH_REMAINDER,
    STD_MATH_DIV,
];

/// The `yan_rt::math::rounded` op and operand count of a `std.math` function with a `Round` mode.
pub(super) fn rounded_op(id: Id) -> Option<(i128, usize)> {
    Some(match id {
        STD_MATH_ADD => (0, 2),
        STD_MATH_SUB => (1, 2),
        STD_MATH_MUL => (2, 2),
        STD_MATH_DIV => (3, 2),
        STD_MATH_FMA => (4, 3),
        STD_MATH_SQRT => (5, 1),
        STD_MATH_FLOOR_DIV => (6, 2),
        STD_MATH_FLOOR_MOD => (7, 2),
        _ => return None,
    })
}

/// The variants of `math.Round` in declaration order, which is the order of their tags.
const ROUND: [&str; 4] = ["NearestEven", "Up", "Down", "TowardZero"];

/// The tag of a literal `math.Round` variant.
fn round_tag(n: &str) -> Option<i128> {
    Some(ROUND.iter().position(|v| *v == n)? as i128)
}

impl super::Fn<'_, '_> {
    /// The mode of rounding argument `a`: the tag of a literal `math.Round` variant, or the tag
    /// slot of a local of std's `Round`. A std default beside a module's own `Round` that takes
    /// a variant's name is a constructor of the copy `std.math.Round`, so a local (#4125).
    pub(super) fn round_mode(&self, a: &y::Atom) -> Option<Operand> {
        let y::Atom::Name(n, _) = a else { return None };
        let Some(v) = self.names.get(n) else {
            return round_tag(n).map(Operand::Int);
        };
        let super::Shape::Sum(s, vs) = &v.shape else {
            return None;
        };
        let round = *s == self.std_name("math", "Round")
            && vs.len() == ROUND.len()
            && (vs.iter().zip(ROUND)).all(|((v, fs), r)| v == r && fs.is_empty());
        round.then(|| Self::ops(v).swap_remove(0))
    }

    /// The tag of the variant of std's `Round` that `r` makes, if it makes one.
    pub(super) fn round_ctor(&self, r: &y::Rhs) -> Option<i128> {
        let y::Rhs::Ctor(y::Ctor::Named { path, fields, .. }) = r else {
            return None;
        };
        let (v, sum) = path.split_last()?;
        let round = sum.join(".") == self.std_name("math", "Round") && fields.is_empty();
        round.then(|| round_tag(v)).flatten()
    }

    /// Whether rounding argument `a` is known to be nearest-even, which is all that the functions
    /// of [`MATH1`] and [`MATH2`], `pow` and `pown` have.
    pub(super) fn nearest_even(&self, a: &y::Atom) -> bool {
        let y::Atom::Name(n, _) = a else { return false };
        match self.names.get(n) {
            None => n == ROUND[0],
            Some(v) => (self.rounds.get(n)).is_some_and(|(l, tag)| (v.locals[0], 0) == (*l, *tag)),
        }
    }

    /// `math.floor_divmod` as the two `yan_rt::math::rounded` calls of `floor_div` and
    /// `floor_mod`, `math.remquo` as `remainder` and its quotient (RFC 0171), `math.roundeven`,
    /// `math.round` and `math.logb` (RFC 0172 D3, D4), `math.to_bits` and `math.from_bits` as
    /// the runtime's bit-exact conversions (RFC 0172 D9), and `x.hex()` on a float (D10). Returns whether
    /// `id` was one of them.
    pub(super) fn floored_call(
        &mut self,
        id: Id,
        c: &y::Call,
        dst: Option<super::Var>,
    ) -> super::R<bool> {
        use crate::{RtFn, Ty};
        let args = Self::value_args(c)?;
        let ops = match (id, args.as_slice()) {
            (STD_MATH_FLOOR_DIVMOD, [(_, x), (_, y), (_, round)]) => {
                let Some(mode) = self.round_mode(round) else {
                    return super::unsupported(
                        "`math.floor_divmod` with a rounding that is not a literal",
                    );
                };
                let (x, y) = (self.scalar1(x)?, self.scalar1(y)?);
                let mut out = Vec::new();
                for op in [6, 7] {
                    let args = vec![
                        Operand::Int(op),
                        mode.clone(),
                        x.clone(),
                        y.clone(),
                        Operand::F64(0.0),
                    ];
                    out.push(self.rt(RtFn::Rounded, Ty::F64, args));
                }
                out
            }
            (STD_MATH_REMQUO, [(_, x), (_, y)]) => {
                let (x, y) = (self.scalar1(x)?, self.scalar1(y)?);
                let op = MATH2
                    .iter()
                    .position(|&i| i == STD_MATH_REMAINDER)
                    .unwrap_or(0) as i128;
                let r = self.rt(
                    RtFn::Math2,
                    Ty::F64,
                    vec![Operand::Int(op), x.clone(), y.clone()],
                );
                let q = self.rt(RtFn::RemquoQ, super::I64, vec![x, y]);
                vec![r, q]
            }
            (STD_MATH_ROUNDEVEN | STD_MATH_ROUND | STD_MATH_LOGB, [(_, x)]) => {
                let x = self.scalar1(x)?;
                let f = match id {
                    STD_MATH_ROUNDEVEN => RtFn::RoundEven,
                    STD_MATH_ROUND => RtFn::RoundAway,
                    _ => RtFn::Logb,
                };
                vec![self.rt(f, Ty::F64, vec![x])]
            }
            (STD_NUM_HEX, [(_, x)]) => {
                let x = self.scalar1(x)?;
                vec![self.rt(RtFn::FloatHex, Ty::Ptr, vec![x])]
            }
            (STD_MATH_TO_BITS, [(_, x)]) => {
                let x = self.scalar1(x)?;
                let u64 = Ty::Int(crate::IntTy {
                    bits: 64,
                    signed: false,
                });
                vec![self.rt(RtFn::F64ToBits, u64, vec![x])]
            }
            (STD_MATH_FROM_BITS, [(_, b)]) => {
                let b = self.scalar1(b)?;
                vec![self.rt(RtFn::F64FromBits, Ty::F64, vec![b])]
            }
            _ => return Ok(false),
        };
        if let Some(d) = &dst {
            self.copy_to(&d.locals.clone(), ops);
        }
        Ok(true)
    }
}
