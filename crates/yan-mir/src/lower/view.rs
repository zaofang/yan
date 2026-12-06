//! `View[T]` (4.5) in native code: the list block it borrows, the index of its first element and
//! its length, three slots. Reading an element checks it against the view's length and reads the
//! list's slot; making, slicing and passing a view copy no element.

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// The slots of element `i` of the view `v`; a `bounds` panic with the view's length when
    /// there is none.
    pub(super) fn view_elem(&mut self, v: &[Operand], i: Operand) -> At {
        let (block, start, len) = (v[0].clone(), v[1].clone(), v[2].clone());
        let fields = |me: &mut Self| {
            let (index, length) = (me.lit("index"), me.lit("length"));
            vec![(index, i.clone()), (length, len.clone())]
        };
        let low = self.scalar_op(ScalarOp::Ge, I64, vec![i.clone(), Operand::Int(0)]);
        let f = fields(self);
        self.check_fields(low, "bounds", f);
        let high = self.scalar_op(ScalarOp::Lt, I64, vec![i.clone(), len.clone()]);
        let f = fields(self);
        self.check_fields(high, "bounds", f);
        let k = self.scalar_op(ScalarOp::AddChecked, I64, vec![start, i]);
        At::Mem(self.rt(RtFn::ListAt, Ty::Ptr, vec![block, k]), 0)
    }

    /// A new list block holding the view's element slots, shallow: its elements stay owned by
    /// the view's source, so it is freed with `ListFree` alone.
    pub(super) fn view_list(&mut self, v: &[Operand]) -> Operand {
        let end = self.scalar_op(ScalarOp::AddChecked, I64, vec![v[1].clone(), v[2].clone()]);
        self.rt(
            RtFn::ListSliceExact,
            Ty::Ptr,
            vec![v[0].clone(), v[1].clone(), end],
        )
    }

    /// Lowers the std calls on views; false for any other call.
    pub(super) fn view_call(
        &mut self,
        id: registry::Id,
        c: &y::Call,
        dst: Option<&Var>,
    ) -> R<bool> {
        if ![
            id::STD_LIST_VIEW,
            id::STD_LIST_OF_VIEW,
            id::STD_VIEW_LEN,
            id::STD_VIEW_SLICE_CLAMPED,
        ]
        .contains(&id)
        {
            return Ok(false);
        }
        let args = Self::value_args(c)?;
        let (v, s) = self.atom_any(args[0].1)?;
        let out = match (id, &s) {
            (id::STD_LIST_VIEW, Shape::List(_)) => {
                let n = self.rt(RtFn::ListLen, I64, vec![v[0].clone()]);
                vec![v[0].clone(), Operand::Int(0), n]
            }
            (id::STD_LIST_OF_VIEW, Shape::View(e)) => {
                let l = self.view_list(&v);
                if Self::has_heap(e) {
                    let n = self.rt(RtFn::ListLen, I64, vec![l.clone()]);
                    self.each(n, |me, i| {
                        let at = At::Mem(me.rt(RtFn::ListAt, Ty::Ptr, vec![l.clone(), i]), 0);
                        let ev = me.read(&at, e);
                        let c = me.clone_value(ev, e)?;
                        me.write(&at, c);
                        Ok(())
                    })?;
                }
                vec![l]
            }
            (id::STD_VIEW_LEN, Shape::View(_)) => vec![v[2].clone()],
            (id::STD_VIEW_SLICE_CLAMPED, Shape::View(_)) => {
                let opt = option(Shape::Scalar(I64));
                let lo = self.atom(args[1].1, &opt)?;
                let hi = self.atom(args[2].1, &opt)?;
                let len = v[2].clone();
                let lo = self.slice_bound(&opt, &lo, Operand::Int(0), &len);
                let hi = self.slice_bound(&opt, &hi, len.clone(), &len);
                let n = self.scalar_op(ScalarOp::SubChecked, I64, vec![hi, lo.clone()]);
                let empty = self.scalar_op(ScalarOp::Lt, I64, vec![n.clone(), Operand::Int(0)]);
                let n = self.pick(empty, Operand::Int(0), n);
                let start = self.scalar_op(ScalarOp::AddChecked, I64, vec![v[1].clone(), lo]);
                vec![v[0].clone(), start, n]
            }
            _ => return unsupported(format!("call of `{}`", c.path.join("."))),
        };
        if let Some(d) = dst {
            self.copy_to(&d.locals.clone(), out);
        }
        Ok(true)
    }

    /// A slice bound `b` (an `int | None` of shape `opt`) clamped to `0..=len` as a list slice
    /// clamps it (R286): `None` is `default`, a negative bound counts from the end.
    fn slice_bound(
        &mut self,
        opt: &Shape,
        b: &[Operand],
        default: Operand,
        len: &Operand,
    ) -> Operand {
        let (tag, at, _) = opt.variant("Some").expect("an option");
        let x = b[at].clone();
        let neg = self.scalar_op(ScalarOp::Lt, I64, vec![x.clone(), Operand::Int(0)]);
        let from_end = self.scalar_op(ScalarOp::AddChecked, I64, vec![x.clone(), len.clone()]);
        let below = self.scalar_op(ScalarOp::Lt, I64, vec![from_end.clone(), Operand::Int(0)]);
        let from_end = self.pick(below, Operand::Int(0), from_end);
        let over = self.scalar_op(ScalarOp::Gt, I64, vec![x.clone(), len.clone()]);
        let from_start = self.pick(over, len.clone(), x);
        let clamped = self.pick(neg, from_end, from_start);
        let some = self.scalar_op(ScalarOp::Eq, I64, vec![b[0].clone(), Operand::Int(tag)]);
        self.pick(some, clamped, default)
    }
}
