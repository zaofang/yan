//! An integer sum is exact and checked once (R382, R1409, decision #2980, #2954 item 2): native
//! code adds the terms as an `int128`, through `yan_rt::wide` as `add_checked_i128` does, and
//! narrows the total with `checked_as` to the element type, as the interpreter's `iter::sum`
//! does. Whether a sum overflows then depends on its total only, never on the order of its
//! terms.

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// A total of zero: the words `hi`, `lo` of an `int128`.
    pub(super) fn int_sum_start(&mut self) -> [Local; 2] {
        let acc = [self.local(I64), self.local(I64)];
        for w in acc {
            self.emit(Inst::Copy {
                dst: w,
                src: Operand::Int(0),
            });
        }
        acc
    }

    /// `acc += x` for a term `x` of integer type `t` of at most 64 bits, exactly: an `int128`
    /// total of fewer than 2^64 terms cannot overflow.
    pub(super) fn int_sum_add(&mut self, acc: [Local; 2], x: Operand, t: IntTy) {
        let (code, _) = yan_rt::wide::op_of("add_checked_i128").expect("a 128-bit operation");
        let x = if Ty::Int(t) == I64 {
            x
        } else {
            let w = self.local(I64);
            self.emit(Inst::Scalar {
                dst: Some(w),
                op: ScalarOp::WrapAs(IntTy {
                    bits: 64,
                    signed: true,
                }),
                ty: Ty::Int(t),
                args: vec![x],
            });
            Operand::Local(w)
        };
        let sign = if t.signed {
            self.scalar_op(ScalarOp::Shr, I64, vec![x.clone(), Operand::Int(63)])
        } else {
            Operand::Int(0)
        };
        let ops = vec![
            Operand::Int(code.into()),
            Operand::Local(acc[0]),
            Operand::Local(acc[1]),
            sign,
            x,
        ];
        let p = self.rt(RtFn::WideOp, Ty::Ptr, ops);
        let words = self.read(&At::Words(p, 0), &time::wide("i128"));
        self.copy_to(&acc, words);
    }

    /// The total as a `t`, panicking `overflow` when it is outside `t`'s range.
    pub(super) fn int_sum_total(&mut self, acc: [Local; 2], t: IntTy) -> Operand {
        let to = format!("{}{}", if t.signed { 'i' } else { 'u' }, t.bits);
        let code =
            yan_rt::wide::conv_of(&format!("checked_as_i128_{to}")).expect("a 128-bit conversion");
        let ops = vec![
            Operand::Int(code.into()),
            Operand::Local(acc[0]),
            Operand::Local(acc[1]),
        ];
        let p = self.rt(RtFn::WideConv, Ty::Ptr, ops);
        self.read(&At::Words(p, 1), &Shape::Scalar(Ty::Int(t)))
            .remove(0)
    }
}
