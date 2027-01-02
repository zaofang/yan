//! `==` and order of values `yan_rt::map` has no key schema for (lists, recursive types): part by
//! part, a part with a schema through the runtime, a recurrence through an out-of-line walk.

use super::*;

impl Fn<'_, '_> {
    /// Two operands of one type, either of which may be a fieldless variant of a sum. `want` is
    /// the type the call names (`std.cmp.lt[T]`), which resolves two bare variants.
    pub(super) fn atom_pair(
        &mut self,
        a: &y::Atom,
        b: &y::Atom,
        want: Option<Shape>,
    ) -> R<(Vec<Operand>, Shape, Vec<Operand>, Shape)> {
        let unbound =
            |me: &Self, x: &y::Atom| matches!(x, y::Atom::Name(n, _) if !me.names.contains_key(n));
        if let Some(s) = want.filter(|_| unbound(self, a) && unbound(self, b)) {
            let (x, y) = (self.atom(a, &s)?, self.atom(b, &s)?);
            return Ok((x, s.clone(), y, s));
        }
        if unbound(self, a) && !unbound(self, b) {
            let (y, sy) = self.atom_any(b)?;
            let x = self.atom(a, &sy)?;
            return Ok((x, sy.clone(), y, sy));
        }
        let (x, sx) = self.atom_any(a)?;
        let y = self.atom(b, &sx)?;
        Ok((x, sx.clone(), y, sx))
    }

    /// `a == b`, both of shape `s`, borrowed.
    pub(super) fn eq_value(&mut self, s: &Shape, a: &[Operand], b: &[Operand]) -> R<Operand> {
        // An integer or `bool` is one word, compared in place.
        if let Shape::Scalar(t @ (Ty::Int(_) | Ty::Bool)) = s {
            return Ok(self.scalar_op(ScalarOp::Eq, *t, vec![a[0].clone(), b[0].clone()]));
        }
        if Self::keyable(s) {
            return self.key_eq(s, a.to_vec(), b.to_vec(), "std.cmp.eq");
        }
        if let Some(r) = self.walk_pair(knot::Walk::Eq, s, a, b) {
            return Ok(r);
        }
        self.eq_body(s, a, b)
    }

    /// `eq_value` of a type with no key schema, its own type expanded and the types it holds called.
    pub(super) fn eq_body(&mut self, s: &Shape, a: &[Operand], b: &[Operand]) -> R<Operand> {
        let r = self.local(Ty::Bool);
        let set = |me: &mut Self, v: Operand| me.emit(Inst::Copy { dst: r, src: v });
        set(self, Operand::Bool(true));
        match s {
            Shape::Rec(..) | Shape::Tuple(_) => {
                for (_, at, f) in s.fields().expect("an aggregate") {
                    let w = f.width();
                    self.when(Operand::Local(r), |me| {
                        let e = me.eq_value(f, &a[at..at + w], &b[at..at + w])?;
                        set(me, e);
                        Ok(())
                    })?;
                }
            }
            Shape::Sum(_, vs) => {
                let same = self.scalar_op(ScalarOp::Eq, I64, vec![a[0].clone(), b[0].clone()]);
                set(self, same.clone());
                self.when(same, |me| {
                    me.each_variant(vs, &a[0], |me, at, fs| {
                        let mut at = at;
                        for (_, f) in fs {
                            let w = f.width();
                            me.when(Operand::Local(r), |me| {
                                let e = me.eq_value(f, &a[at..at + w], &b[at..at + w])?;
                                set(me, e);
                                Ok(())
                            })?;
                            at += w;
                        }
                        Ok(())
                    })
                })?;
            }
            Shape::List(e) => {
                let (la, lb) = (a[0].clone(), b[0].clone());
                let na = self.rt(RtFn::ListLen, I64, vec![la.clone()]);
                let nb = self.rt(RtFn::ListLen, I64, vec![lb.clone()]);
                let same = self.scalar_op(ScalarOp::Eq, I64, vec![na.clone(), nb]);
                set(self, same);
                self.each(na, |me, i| {
                    me.when(Operand::Local(r), |me| {
                        let x = me.borrowed_element(std::slice::from_ref(&la), i.clone(), e);
                        let y = me.borrowed_element(std::slice::from_ref(&lb), i, e);
                        let v = me.eq_value(e, &x, &y)?;
                        set(me, v);
                        Ok(())
                    })
                })?;
            }
            // Two `StrView`s are equal when their bytes are (3.3).
            Shape::StrView => {
                let (x, y) = (self.str_view_copy(a), self.str_view_copy(b));
                let e = self.eq_value(
                    &Shape::Str,
                    std::slice::from_ref(&x),
                    std::slice::from_ref(&y),
                )?;
                set(self, e);
                self.free(RtFn::StrFree, x);
                self.free(RtFn::StrFree, y);
            }
            Shape::View(e) => {
                // Equal lengths, then the elements pairwise from each view's start (4.5).
                let same = self.scalar_op(ScalarOp::Eq, I64, vec![a[2].clone(), b[2].clone()]);
                set(self, same);
                self.each(a[2].clone(), |me, i| {
                    me.when(Operand::Local(r), |me| {
                        let ia =
                            me.scalar_op(ScalarOp::AddChecked, I64, vec![a[1].clone(), i.clone()]);
                        let ib = me.scalar_op(ScalarOp::AddChecked, I64, vec![b[1].clone(), i]);
                        let x = me.borrowed_element(&Self::view_src(a), ia, e);
                        let y = me.borrowed_element(&Self::view_src(b), ib, e);
                        let v = me.eq_value(e, &x, &y)?;
                        set(me, v);
                        Ok(())
                    })
                })?;
            }
            _ => return unsupported("`==` on this type"),
        }
        Ok(Operand::Local(r))
    }

    /// The order of `a` and `b`, both of shape `s`, borrowed: -1, 0 or 1, as `yan_rt::map` orders
    /// keys (fields in order, a sum's variants in declaration order, lists lexicographically).
    pub(super) fn cmp_value(&mut self, s: &Shape, a: &[Operand], b: &[Operand]) -> R<Operand> {
        // A float by `total_cmp` (7.7, RFC 0169 D4), one runtime call with no key buffer.
        if matches!(s, Shape::Scalar(Ty::F64)) {
            return Ok(self.rt(RtFn::FloatCmp, I64, vec![a[0].clone(), b[0].clone()]));
        }
        if *s == Shape::Str {
            return Ok(self.rt(RtFn::StrCmp, I64, vec![a[0].clone(), b[0].clone()]));
        }
        // An integer in place, by its sign and width: -1, 0 or 1.
        if let Shape::Scalar(t @ Ty::Int(_)) = s {
            let (x, y) = (a[0].clone(), b[0].clone());
            let o = self.local(I64);
            self.emit(Inst::Copy {
                dst: o,
                src: Operand::Int(0),
            });
            for (op, v) in [(ScalarOp::Lt, -1), (ScalarOp::Gt, 1)] {
                let hit = self.scalar_op(op, *t, vec![x.clone(), y.clone()]);
                self.when(hit, |me| {
                    me.emit(Inst::Copy {
                        dst: o,
                        src: Operand::Int(v),
                    });
                    Ok(())
                })?;
            }
            return Ok(Operand::Local(o));
        }
        // An aggregate field by field, in place, but for one of std that compares as one value.
        let parts = matches!(s, Shape::Tuple(_) | Shape::Rec(..)) && !self.one_key(s);
        let mut schema = String::new();
        if !parts && self.key_schema(s, &mut schema).is_ok() {
            let schema = self.lit(&schema);
            let (x, y) = (self.key_buf(a.to_vec()), self.key_buf(b.to_vec()));
            let o = self.rt(RtFn::KeyCmp, I64, vec![schema, x.clone(), y.clone()]);
            return Ok(o);
        }
        if let Some(o) = self.walk_pair(knot::Walk::Cmp, s, a, b) {
            return Ok(o);
        }
        self.cmp_body(s, a, b)
    }

    /// `cmp_value` of a type with no key schema, its own type expanded and the types it holds called.
    pub(super) fn cmp_body(&mut self, s: &Shape, a: &[Operand], b: &[Operand]) -> R<Operand> {
        // A `@layout(bits(uN))` record orders by its fields, not by the integer they are packed in.
        if let Some((xs, fs)) = self.bit_fields(s, a) {
            let (ys, _) = self.bit_fields(s, b).expect("one shape");
            let fields = Shape::Tuple(fs.into_iter().map(|(_, f)| f).collect());
            return self.cmp_body(&fields, &xs, &ys);
        }
        let o = self.local(I64);
        let set = |me: &mut Self, v: Operand| me.emit(Inst::Copy { dst: o, src: v });
        set(self, Operand::Int(0));
        let tied = |me: &mut Self| {
            me.scalar_op(ScalarOp::Eq, I64, vec![Operand::Local(o), Operand::Int(0)])
        };
        match s {
            Shape::Rec(..) | Shape::Tuple(_) => {
                for (_, at, f) in s.fields().expect("an aggregate") {
                    let w = f.width();
                    let t = tied(self);
                    self.when(t, |me| {
                        let c = me.cmp_value(f, &a[at..at + w], &b[at..at + w])?;
                        set(me, c);
                        Ok(())
                    })?;
                }
            }
            Shape::Sum(_, vs) => {
                let c = self.cmp_ints(a[0].clone(), b[0].clone());
                set(self, c);
                let t = tied(self);
                self.when(t, |me| {
                    me.each_variant(vs, &a[0], |me, at, fs| {
                        let mut at = at;
                        for (_, f) in fs {
                            let w = f.width();
                            let t = tied(me);
                            me.when(t, |me| {
                                let c = me.cmp_value(f, &a[at..at + w], &b[at..at + w])?;
                                set(me, c);
                                Ok(())
                            })?;
                            at += w;
                        }
                        Ok(())
                    })
                })?;
            }
            // `StrView`s order by their bytes, as `Str`s do (3.3).
            Shape::StrView => {
                let (x, y) = (self.str_view_copy(a), self.str_view_copy(b));
                let c = self.cmp_value(
                    &Shape::Str,
                    std::slice::from_ref(&x),
                    std::slice::from_ref(&y),
                )?;
                set(self, c);
                self.free(RtFn::StrFree, x);
                self.free(RtFn::StrFree, y);
            }
            // Lexicographic; a view is the run of its list block from its start (4.5).
            Shape::List(e) | Shape::View(e) => {
                let run = |me: &mut Self, v: &[Operand]| match s {
                    Shape::View(_) => (Self::view_src(v), v[1].clone(), v[2].clone()),
                    _ => {
                        let n = me.rt(RtFn::ListLen, I64, vec![v[0].clone()]);
                        (vec![v[0].clone()], Operand::Int(0), n)
                    }
                };
                let (la, oa, na) = run(self, a);
                let (lb, ob, nb) = run(self, b);
                let shorter = self.scalar_op(ScalarOp::Le, I64, vec![na.clone(), nb.clone()]);
                let n = self.local(I64);
                let (ta, tb) = self.branch(shorter);
                let join = self.block_new();
                for (blk, len) in [(ta, na.clone()), (tb, nb.clone())] {
                    self.cur = blk;
                    self.emit(Inst::Copy { dst: n, src: len });
                    self.goto(join);
                }
                self.each(Operand::Local(n), |me, i| {
                    let t = tied(me);
                    me.when(t, |me| {
                        // A list's run starts at 0, so its position is `i` itself.
                        let mut at = |o: &Operand, i: Operand| match o {
                            Operand::Int(0) => i,
                            o => me.scalar_op(ScalarOp::AddChecked, I64, vec![o.clone(), i]),
                        };
                        let (ia, ib) = (at(&oa, i.clone()), at(&ob, i));
                        let x = me.borrowed_element(&la, ia, e);
                        let y = me.borrowed_element(&lb, ib, e);
                        let c = me.cmp_value(e, &x, &y)?;
                        set(me, c);
                        Ok(())
                    })
                })?;
                let t = tied(self);
                self.when(t, |me| {
                    let c = me.cmp_ints(na, nb);
                    set(me, c);
                    Ok(())
                })?;
            }
            _ => return unsupported("an order on this type"),
        }
        Ok(Operand::Local(o))
    }

    /// Walk `w` over `a` and `b` out of line, for a recurrence.
    fn walk_pair(
        &mut self,
        w: knot::Walk,
        s: &Shape,
        a: &[Operand],
        b: &[Operand],
    ) -> Option<Operand> {
        if self.outlined(s) {
            return Some(self.walk_shape(w, s, &[a, b].concat())[0].clone());
        }
        let (k, mut v) = match s {
            Shape::Named(k) => (k, a.to_vec()),
            Shape::Boxed(k) => (k, self.unbox(k, &a[0])),
            _ => return None,
        };
        match s {
            Shape::Boxed(_) => v.extend(self.unbox(k, &b[0])),
            _ => v.extend_from_slice(b),
        }
        Some(self.walk_call(w, k, &v)[0].clone())
    }

    /// Run `f` when `cond` holds, then continue after it.
    pub(super) fn when(&mut self, cond: Operand, f: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        let (then, join) = self.branch(cond);
        self.cur = then;
        f(self)?;
        self.goto(join);
        Ok(())
    }

    /// Run `f` in the arm of the variant of the sum `vs` whose tag is `tag`, with its first slot
    /// and fields, then continue after them.
    fn each_variant(
        &mut self,
        vs: &[(String, Fields)],
        tag: &Operand,
        mut f: impl FnMut(&mut Self, usize, &Fields) -> R<()>,
    ) -> R<()> {
        let on = match tag {
            Operand::Local(l) => *l,
            o => {
                let l = self.local(I64);
                self.emit(Inst::Copy {
                    dst: l,
                    src: o.clone(),
                });
                l
            }
        };
        let join = self.block_new();
        let arms: Vec<BlockId> = vs.iter().map(|_| self.block_new()).collect();
        self.switch(on, arms.clone());
        let mut at = 1;
        for (arm, (_, fs)) in arms.into_iter().zip(vs) {
            self.cur = arm;
            f(self, at, fs)?;
            self.finish(Term::Jump(join));
            at += fs.iter().map(|(_, s)| s.width()).sum::<usize>();
        }
        self.cur = join;
        Ok(())
    }

    /// -1, 0 or 1 as the `I64` `a` is below, equal to or above `b`.
    pub(super) fn cmp_ints(&mut self, a: Operand, b: Operand) -> Operand {
        let o = self.local(I64);
        let lt = self.scalar_op(ScalarOp::Lt, I64, vec![a.clone(), b.clone()]);
        let gt = self.scalar_op(ScalarOp::Gt, I64, vec![a, b]);
        let join = self.block_new();
        let (yes, no) = self.branch(lt);
        self.cur = yes;
        self.emit(Inst::Copy {
            dst: o,
            src: Operand::Int(-1),
        });
        self.goto(join);
        self.cur = no;
        let (yes, no) = self.branch(gt);
        for (blk, v) in [(yes, 1), (no, 0)] {
            self.cur = blk;
            self.emit(Inst::Copy {
                dst: o,
                src: Operand::Int(v),
            });
            self.goto(join);
        }
        Operand::Local(o)
    }

    /// Element `i` of the list block `l`, which keeps it.
    fn borrowed_element(&mut self, src: &[Operand], i: Operand, e: &Shape) -> Vec<Operand> {
        let at = self.run_at(src, i, e);
        self.read(&at, e)
    }
}

#[cfg(test)]
mod tests {
    /// `std.cmp` on an integer or `bool` compares the word in place, with no key buffer (#3308).
    #[test]
    fn integer_and_bool_compares_take_no_key_buffer() {
        let src = "module t\npub fn main(cap io: Io) -> Unit {\n    let _a: i64 = 3\n    let _b: i64 = 4\n    let _c: bool = std.cmp.eq[i64](let _a, let _b)\n    let _d: bool = std.cmp.lt[i64](let _a, let _b)\n    let _x: u8 = 200\n    let _y: u8 = 100\n    let _e: bool = std.cmp.ge[u8](let _x, let _y)\n    let _f: bool = std.cmp.ne[bool](let _c, let _d)\n    ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let text = crate::lower(&m.unwrap()).expect("lowers").to_string();
        assert!(
            !text.contains("key_eq") && !text.contains("key_cmp"),
            "{text}"
        );
    }
}
