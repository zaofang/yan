//! Stable sorts of a list block in native code: a bottom-up merge sort whose comparison is part of
//! the loop, `cmp_value` of the element or of its key. A key is made once an element, before any
//! element moves, as the interpreter makes it.

use super::*;

/// A list the sort moves, and the two buffers its elements pass between.
struct Stream {
    list: Operand,
    of: Shape,
    from: Local,
    to: Local,
}

impl<'a, 'm> Fn<'a, 'm> {
    /// Sorts the list block `l` of elements `e` by themselves.
    pub(super) fn sort_by_value(&mut self, l: Operand, e: &Shape, reverse: bool) -> R<()> {
        self.merge_sort(&[(l, e.clone())], reverse)
    }

    /// Sorts the list block `l` of elements `e` by `key(element)`. With `reverse` the greatest key is
    /// first, and equal keys still keep the order of their elements.
    pub(super) fn sort_keyed(
        &mut self,
        l: Operand,
        e: &Shape,
        key: &(Vec<Operand>, Shape),
        reverse: bool,
    ) -> R<()> {
        let of = &key.1;
        let keys = self.list_new(of);
        let n = self.rt(RtFn::ListLen, I64, vec![l.clone()]);
        self.each(n, |me, i| {
            let at = me.elem_at(l.clone(), i, e);
            let x = me.read(&at, e);
            let k = me.call_closure(&key.0, &[(e, &x)], of);
            me.append(&keys, of, k);
            Ok(())
        })?;
        self.merge_sort(&[(keys.clone(), of.clone()), (l, e.clone())], reverse)?;
        self.glue(&Shape::List(Box::new(of.clone())), &[keys]);
        Ok(())
    }

    /// Puts the elements of every list of `lists`, which are as long, in the order of the first one's.
    /// Each list holds all its elements until the order is found.
    fn merge_sort(&mut self, lists: &[(Operand, Shape)], reverse: bool) -> R<()> {
        let n = self.rt(RtFn::ListLen, I64, vec![lists[0].0.clone()]);
        let some = self.scalar_op(ScalarOp::Gt, I64, vec![n.clone(), Operand::Int(1)]);
        self.when(some, |me| {
            let mut streams = Vec::new();
            for (list, of) in lists {
                let [from, to] = [(); 2].map(|()| {
                    let src = me.rt(RtFn::ListCopy, Ty::Ptr, vec![list.clone()]);
                    let dst = me.local(Ty::Ptr);
                    me.emit(Inst::Copy { dst, src });
                    dst
                });
                let (list, of) = (list.clone(), of.clone());
                streams.push(Stream { list, of, from, to });
            }
            me.passes(&streams, &n, reverse)?;
            for s in &streams {
                let from = Operand::Local(s.from);
                me.each(n.clone(), |me, i| {
                    let at = me.elem_at(from.clone(), i.clone(), &s.of);
                    let x = me.read(&at, &s.of);
                    let at = me.elem_at(s.list.clone(), i, &s.of);
                    me.write(&at, x);
                    Ok(())
                })?;
                me.free(RtFn::ListFree, from);
                me.free(RtFn::ListFree, Operand::Local(s.to));
            }
            Ok(())
        })
    }

    /// Merges the runs of 1, 2, 4 and so on of the `n` elements `from` holds, into `to`, which then is
    /// `from`.
    fn passes(&mut self, streams: &[Stream], n: &Operand, reverse: bool) -> R<()> {
        let width = self.index(Operand::Int(1));
        self.repeat_while(
            |me| me.scalar_op(ScalarOp::Lt, I64, vec![Operand::Local(width), n.clone()]),
            |me| {
                let start = me.index(Operand::Int(0));
                me.repeat_while(
                    |me| me.scalar_op(ScalarOp::Lt, I64, vec![Operand::Local(start), n.clone()]),
                    |me| {
                        let mid = me.up_to(Operand::Local(start), width, n);
                        let end = me.up_to(mid.clone(), width, n);
                        me.merge(streams, [Operand::Local(start), mid, end.clone()], reverse)?;
                        me.emit(Inst::Copy {
                            dst: start,
                            src: end,
                        });
                        Ok(())
                    },
                )?;
                for s in streams {
                    let held = me.local(Ty::Ptr);
                    for (dst, src) in [(held, s.from), (s.from, s.to), (s.to, held)] {
                        me.emit(Inst::Copy {
                            dst,
                            src: Operand::Local(src),
                        });
                    }
                }
                let w = Operand::Local(width);
                let src = me.scalar_op(ScalarOp::Add, I64, vec![w.clone(), w]);
                me.emit(Inst::Copy { dst: width, src });
                Ok(())
            },
        )
    }

    /// Merges the sorted runs `start..mid` and `mid..end`: the next element is the left run's unless
    /// the right one's comes strictly before it.
    fn merge(
        &mut self,
        streams: &[Stream],
        [start, mid, end]: [Operand; 3],
        reverse: bool,
    ) -> R<()> {
        let left = self.index(start.clone());
        let right = self.index(mid.clone());
        let out = self.index(start);
        self.repeat_while(
            |me| me.scalar_op(ScalarOp::Lt, I64, vec![Operand::Local(out), end.clone()]),
            |me| {
                let next = me.block_new();
                let take = [me.block_new(), me.block_new()];
                let (l, r) = (Operand::Local(left), Operand::Local(right));
                let none = me.scalar_op(ScalarOp::Ge, I64, vec![l.clone(), mid.clone()]);
                me.fork(none, take[1]);
                let none = me.scalar_op(ScalarOp::Ge, I64, vec![r.clone(), end.clone()]);
                me.fork(none, take[0]);
                let by = &streams[0];
                let at = me.elem_at(Operand::Local(by.from), l, &by.of);
                let x = me.read(&at, &by.of);
                let at = me.elem_at(Operand::Local(by.from), r, &by.of);
                let y = me.read(&at, &by.of);
                let c = me.cmp_value(&by.of, &y, &x)?;
                let before = if reverse { ScalarOp::Gt } else { ScalarOp::Lt };
                let before = me.scalar_op(before, I64, vec![c, Operand::Int(0)]);
                me.finish(Term::Branch {
                    cond: before,
                    then: take[1],
                    els: take[0],
                });
                for (block, run) in take.into_iter().zip([left, right]) {
                    me.cur = block;
                    for s in streams {
                        let at = me.elem_at(Operand::Local(s.from), Operand::Local(run), &s.of);
                        let x = me.read(&at, &s.of);
                        let at = me.elem_at(Operand::Local(s.to), Operand::Local(out), &s.of);
                        me.write(&at, x);
                    }
                    me.step(run);
                    me.goto(next);
                }
                me.step(out);
                Ok(())
            },
        )
    }

    fn index(&mut self, src: Operand) -> Local {
        let dst = self.local(I64);
        self.emit(Inst::Copy { dst, src });
        dst
    }

    fn step(&mut self, i: Local) {
        let args = vec![Operand::Local(i), Operand::Int(1)];
        let src = self.scalar_op(ScalarOp::Add, I64, args);
        self.emit(Inst::Copy { dst: i, src });
    }

    /// `at + width`, or `n` when that is less.
    fn up_to(&mut self, at: Operand, width: Local, n: &Operand) -> Operand {
        let to = self.scalar_op(ScalarOp::Add, I64, vec![at, Operand::Local(width)]);
        let over = self.scalar_op(ScalarOp::Gt, I64, vec![to.clone(), n.clone()]);
        self.pick(over, n.clone(), to)
    }

    /// Goes to `to` when `cond` holds, and on here when it does not.
    fn fork(&mut self, cond: Operand, to: BlockId) {
        let els = self.block_new();
        self.finish(Term::Branch {
            cond,
            then: to,
            els,
        });
        self.cur = els;
    }

    fn repeat_while(
        &mut self,
        cond: impl FnOnce(&mut Self) -> Operand,
        body: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<()> {
        let head = self.block_new();
        self.goto(head);
        let more = cond(self);
        let (run, done) = self.branch(more);
        self.cur = run;
        body(self)?;
        self.goto(head);
        self.cur = done;
        Ok(())
    }
}
