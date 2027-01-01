use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// Element `i` of the list block `l`, whose elements are `e`: `rt.list_at` with `e`'s size,
    /// which native code indexes by without reading the block's header (#3345).
    pub(super) fn elem_at(&mut self, l: Operand, i: Operand, e: &Shape) -> At {
        let e = self.types.layouts.mem(e);
        let size = Operand::Int(e.elem.size.into());
        let p = self.rt(RtFn::ListAt, Ty::Ptr, vec![l, i, size]);
        At::Mem(p, e.cells)
    }

    /// The `e` at the address `p`.
    pub(super) fn pointee(&self, p: Operand, e: &Shape) -> At {
        At::Mem(p, self.types.layouts.mem(e).cells)
    }

    /// Element `i` of the `deque` or `heap` block `l`, which holds images.
    pub(super) fn image_at(&mut self, l: Operand, i: Operand, e: &Shape) -> At {
        let size = Operand::Int(8 * e.width() as i128);
        At::Words(self.rt(RtFn::ListAt, Ty::Ptr, vec![l, i, size]), 0)
    }

    /// Element `i` of the list, `deque` or `heap` block `l` of shape `s`.
    pub(super) fn item_at(&mut self, l: Operand, i: Operand, s: &Shape) -> At {
        match s {
            Shape::List(e) => self.elem_at(l, i, e),
            Shape::Heap(e) | Shape::Deque(e) => self.image_at(l, i, e),
            _ => unreachable!("a block of elements"),
        }
    }

    /// The operands that say how a list holds elements `e`: their size and their layout's text, 0
    /// when it holds images (`yan_rt::elem`).
    fn stored(&mut self, e: &Shape) -> [Operand; 2] {
        let e = self.types.layouts.mem(e).elem;
        let text = if e.is_image() {
            Operand::Int(0)
        } else {
            self.lit(&e.to_string())
        };
        [Operand::Int(e.size.into()), text]
    }

    pub(super) fn list_new(&mut self, e: &Shape) -> Operand {
        let how = self.stored(e);
        self.rt(RtFn::ListNew, Ty::Ptr, how.into())
    }

    /// A new list of `n` elements, for the program to write.
    pub(super) fn list_filled(&mut self, e: &Shape, n: i128) -> Operand {
        let [size, text] = self.stored(e);
        self.rt(RtFn::ListFilled, Ty::Ptr, vec![size, text, Operand::Int(n)])
    }

    /// An empty `deque` or `heap` block, which holds images: `yan-rt` orders and moves them.
    fn images_new(&mut self, e: &Shape) -> Operand {
        let size = Operand::Int(8 * e.width() as i128);
        self.rt(RtFn::ListNew, Ty::Ptr, vec![size, Operand::Int(0)])
    }

    /// The owned list block `l` of elements `e`, made to hold images (`to_images`) or back.
    pub(super) fn restore(&mut self, l: &Operand, e: &Shape, to_images: bool) {
        let how = self.stored(e);
        if how[1] == Operand::Int(0) {
            return;
        }
        let [size, text] = if to_images {
            [Operand::Int(8 * e.width() as i128), Operand::Int(0)]
        } else {
            how
        };
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::ListStoreAs,
            args: vec![l.clone(), size, text],
        });
    }

    /// Appends `v`, an `e`, to the list block `l`. `rt.list_push` has `e`'s size, as `rt.list_at`
    /// does ([`Fn::elem_at`]).
    pub(super) fn append(&mut self, l: &Operand, e: &Shape, v: Vec<Operand>) {
        let size = Operand::Int(self.types.layouts.mem(e).elem.size.into());
        let p = self.rt(RtFn::ListPush, Ty::Ptr, vec![l.clone(), size]);
        self.write(&self.pointee(p, e), v);
    }

    /// Inserts `v`, an `e`, at index `i` of the list block `l`, as `list.insert` clamps it.
    pub(super) fn insert_at(&mut self, l: &Operand, i: &Operand, e: &Shape, v: Vec<Operand>) {
        let p = self.rt(RtFn::ListInsert, Ty::Ptr, vec![l.clone(), i.clone()]);
        self.write(&self.pointee(p, e), v);
    }

    pub(super) fn deque_call(&mut self, id: registry::Id, c: &y::Call, dst: Option<Var>) -> R<()> {
        let args = Self::value_args(c)?;
        let set = |me: &mut Self, v: Vec<Operand>| {
            if let Some(d) = &dst {
                me.copy_to(&d.locals.clone(), v);
            }
        };
        if id == id::STD_PRELUDE_DEQUE {
            let [y::TArg::Type(t)] = c.targs.as_slice() else {
                return unsupported("`deque` without its element type");
            };
            let e = self.shape(t)?;
            let (src, limit) = match args.as_slice() {
                [] => (None, None),
                [a] => (Some(*a), None),
                [a, m] => (Some(*a), Some(m.1)),
                _ => return unsupported("`deque` with extra arguments"),
            };
            let l = match src {
                Some((conv, a)) => {
                    let (_, s) = self.atom_any(a)?;
                    if !matches!(s, Shape::List(_)) {
                        return unsupported("`deque` of a non-list");
                    }
                    let l = self.owned(&conv, a, &s)?.remove(0);
                    self.restore(&l, &e, true);
                    l
                }
                None => self.images_new(&e),
            };
            // `maxlen` is an `int | None`: `None` leaves the deque unbounded.
            let l = match limit {
                Some(m) => {
                    let (some, m) = self.opt_int(m)?;
                    let r = self.local(Ty::Ptr);
                    let (bounded, open) = self.branch(some);
                    let join = self.block_new();
                    self.cur = bounded;
                    let d = self.images_new(&e);
                    self.emit(Inst::Rt {
                        dst: None,
                        f: RtFn::DqLimit,
                        args: vec![d.clone(), m],
                    });
                    let out = self.rt(RtFn::DqExtend, Ty::Ptr, vec![d.clone(), l.clone()]);
                    self.glue(&Shape::Deque(Box::new(e)), &[out]);
                    self.emit(Inst::Copy { dst: r, src: d });
                    self.goto(join);
                    self.cur = open;
                    self.emit(Inst::Copy { dst: r, src: l });
                    self.goto(join);
                    Operand::Local(r)
                }
                None => l,
            };
            set(self, vec![l]);
            return Ok(());
        }
        let Some((_, h)) = args.first() else {
            return unsupported(format!("call of `{}`", c.path.join(".")));
        };
        let (mut v, s) = self.atom_any(h)?;
        let Shape::Deque(e) = s else {
            return unsupported("a `deque` call on a non-deque");
        };
        let l = v.remove(0);
        let w = e.width() as i128;
        match (id, &args[1..]) {
            (id::STD_COLLECTIONS_DEQUE_LEN, []) => {
                let r = self.rt(RtFn::ListLen, I64, vec![l]);
                set(self, vec![r]);
            }
            (
                id::STD_COLLECTIONS_DEQUE_APPEND | id::STD_COLLECTIONS_DEQUE_APPENDLEFT,
                [(xc, x)],
            ) => {
                let front = i128::from(id == id::STD_COLLECTIONS_DEQUE_APPENDLEFT);
                let x = self.owned(xc, x, &e)?;
                let xb = self.key_buf(x);
                let out = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(w)]);
                let evicted = self.rt(
                    RtFn::DqPush,
                    I64,
                    vec![l, Operand::Int(front), xb.clone(), out.clone()],
                );
                if self.has_heap(&e) {
                    let (drop_it, join) = (self.block_new(), self.block_new());
                    let none = self.scalar_op(ScalarOp::Eq, I64, vec![evicted, Operand::Int(0)]);
                    let (skip, evict) = self.branch(none);
                    self.cur = skip;
                    self.goto(join);
                    self.cur = evict;
                    self.goto(drop_it);
                    self.cur = drop_it;
                    let old = self.read(&At::Words(out.clone(), 0), &e);
                    self.glue(&e, &old);
                    self.goto(join);
                }
                self.free(RtFn::EnvFree, out);
            }
            (id::STD_COLLECTIONS_DEQUE_POP | id::STD_COLLECTIONS_DEQUE_POPLEFT, []) => {
                let front = i128::from(id == id::STD_COLLECTIONS_DEQUE_POPLEFT);
                let out = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(w)]);
                let ok = self.rt(RtFn::DqPop, I64, vec![l, Operand::Int(front), out.clone()]);
                let empty = self.scalar_op(ScalarOp::Eq, I64, vec![ok, Operand::Int(0)]);
                let (bad, good) = self.branch(empty);
                self.cur = bad;
                self.finish(Term::Panic(if front == 1 {
                    "bounds.popleft_deque"
                } else {
                    "bounds.pop_deque"
                }));
                self.cur = good;
                let v = self.read(&At::Words(out.clone(), 0), &e);
                self.free(RtFn::EnvFree, out);
                set(self, v);
            }
            (id::STD_COLLECTIONS_DEQUE_FIRST | id::STD_COLLECTIONS_DEQUE_LAST, []) => {
                let Some(d) = &dst else {
                    return Ok(());
                };
                let ds = d.shape.clone();
                let n = self.rt(RtFn::ListLen, I64, vec![l.clone()]);
                let empty = self.scalar_op(ScalarOp::Eq, I64, vec![n.clone(), Operand::Int(0)]);
                let (none, some) = self.branch(empty);
                let join = self.block_new();
                self.cur = none;
                set(self, Self::variant_value(&ds, "None", vec![]));
                self.goto(join);
                self.cur = some;
                let i = if id == id::STD_COLLECTIONS_DEQUE_FIRST {
                    Operand::Int(0)
                } else {
                    self.scalar_op(ScalarOp::AddChecked, I64, vec![n, Operand::Int(-1)])
                };
                let at = self.image_at(l, i, &e);
                let top = self.read(&at, &e);
                let top = self.clone_value(top, &e)?;
                set(self, Self::variant_value(&ds, "Some", top));
                self.goto(join);
            }
            (id::STD_COLLECTIONS_DEQUE_EXTEND, [(xc, x)]) => {
                let (_, xs) = self.atom_any(x)?;
                if !matches!(xs, Shape::List(_)) {
                    return unsupported("`deque.extend` of a non-list");
                }
                let src = self.owned(xc, x, &xs)?.remove(0);
                let out = self.rt(RtFn::DqExtend, Ty::Ptr, vec![l, src]);
                self.glue(&Shape::Deque(e), &[out]);
            }
            (id::STD_COLLECTIONS_DEQUE_ROTATE, [(_, n)]) => {
                let n = self.scalar1(n)?;
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::DqRotate,
                    args: vec![l, n],
                });
            }
            (id::STD_COLLECTIONS_DEQUE_CLEAR, []) => {
                let out = self.rt(RtFn::DqTake, Ty::Ptr, vec![l]);
                self.glue(&Shape::Deque(e), &[out]);
            }
            (id::STD_COLLECTIONS_DEQUE_MAXLEN, []) => {
                let Some(d) = &dst else {
                    return Ok(());
                };
                let ds = d.shape.clone();
                let m = self.rt(RtFn::DqMaxlen, I64, vec![l]);
                let none = self.scalar_op(ScalarOp::Le, I64, vec![m.clone(), Operand::Int(-1)]);
                let (n, sm) = self.branch(none);
                let join = self.block_new();
                self.cur = n;
                set(self, Self::variant_value(&ds, "None", vec![]));
                self.goto(join);
                self.cur = sm;
                set(self, Self::variant_value(&ds, "Some", vec![m]));
                self.goto(join);
            }
            (id::STD_COLLECTIONS_DEQUE_CONTAINS, [(_, x)]) => {
                let x = self.atom(x, &e)?;
                let xb = self.key_buf(x);
                let mut schema = String::new();
                self.key_schema(&e, &mut schema)?;
                let schema = self.lit(&schema);
                let r = self.rt(RtFn::DqContains, I64, vec![l, schema, xb.clone()]);
                let r = self.scalar_op(ScalarOp::Ne, I64, vec![r, Operand::Int(0)]);
                set(self, vec![r]);
            }
            _ => return unsupported(format!("call of `{}`", c.path.join("."))),
        }
        Ok(())
    }

    /// `std.itertools`, eagerly: the result is the list its `iter` would yield.
    pub(super) fn itertools_call(
        &mut self,
        id: registry::Id,
        c: &y::Call,
        dst: Option<Var>,
    ) -> R<()> {
        let args = Self::value_args(c)?;
        let Some((_, xs_atom)) = args.first() else {
            return unsupported(format!("call of `{}`", c.path.join(".")));
        };
        let (xv, xs) = self.atom_any(xs_atom)?;
        let Shape::List(e) = xs else {
            return unsupported("`std.itertools` on a non-list");
        };
        let xs = xv[0].clone();
        let n = self.rt(RtFn::ListLen, I64, vec![xs.clone()]);
        let out = match id {
            id::STD_ITERTOOLS_PERMUTATIONS
            | id::STD_ITERTOOLS_COMBINATIONS
            | id::STD_ITERTOOLS_COMBINATIONS_WITH_REPLACEMENT => {
                let kind = match id {
                    id::STD_ITERTOOLS_PERMUTATIONS => select_kind::PERMUTATIONS,
                    id::STD_ITERTOOLS_COMBINATIONS => select_kind::COMBINATIONS,
                    _ => select_kind::WITH_REPLACEMENT,
                };
                let Some((_, r)) = args.get(1) else {
                    return unsupported("`std.itertools` without `r`");
                };
                let r = if id == id::STD_ITERTOOLS_PERMUTATIONS {
                    self.int_or(r, n.clone())?
                } else {
                    self.scalar1(r)?
                };
                self.selections(kind, &xs, &e, n, r)?
            }
            id::STD_ITERTOOLS_PRODUCT => {
                let Some((_, b)) = args.get(1) else {
                    return unsupported("`product` without a second list");
                };
                let (bv, bs) = self.atom_any(b)?;
                let Shape::List(f) = bs else {
                    return unsupported("`product` of a non-list");
                };
                let bl = bv[0].clone();
                let m = self.rt(RtFn::ListLen, I64, vec![bl.clone()]);
                let both = Shape::Tuple(vec![(*e).clone(), (*f).clone()]);
                let out = self.list_new(&both);
                self.each(n, |me, i| {
                    me.each(m.clone(), |me, j| {
                        let mut pair = me.element(&xs, i.clone(), &e)?;
                        pair.extend(me.element(&bl, j, &f)?);
                        me.append(&out, &both, pair);
                        Ok(())
                    })
                })?;
                out
            }
            id::STD_ITERTOOLS_PAIRWISE => {
                let both = Shape::Tuple(vec![(*e).clone(), (*e).clone()]);
                let out = self.list_new(&both);
                let pairs = self.scalar_op(ScalarOp::SubChecked, I64, vec![n, Operand::Int(1)]);
                self.each(pairs, |me, i| {
                    let mut pair = me.element(&xs, i.clone(), &e)?;
                    let next = me.scalar_op(ScalarOp::AddChecked, I64, vec![i, Operand::Int(1)]);
                    pair.extend(me.element(&xs, next, &e)?);
                    me.append(&out, &both, pair);
                    Ok(())
                })?;
                out
            }
            _ => {
                let (Some((_, f)), Some((_, init))) = (args.get(1), args.get(2)) else {
                    return unsupported("`accumulate` without its defaults");
                };
                self.accumulate(c, &xs, n, &e, f, init)?
            }
        };
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::DqLimit,
            args: vec![out.clone(), Operand::Int(0)],
        });
        if let Some(d) = &dst {
            self.copy_to(&d.locals.clone(), vec![out]);
        }
        Ok(())
    }

    /// `accumulate(xs, f, initial)`: the running values, `f` or `+` combining them.
    pub(super) fn accumulate(
        &mut self,
        c: &y::Call,
        xs: &Operand,
        n: Operand,
        e: &Shape,
        f: &y::Atom,
        init: &y::Atom,
    ) -> R<Operand> {
        let step = f;
        let fn_shape = Shape::Fn(vec![e.clone(), e.clone()], Box::new(e.clone()));
        let f = self.atom(f, &option(fn_shape))?;
        let init = self.atom(init, &option(e.clone()))?;
        let add = match e {
            Shape::Scalar(t) if *t == I64 => Some(ScalarOp::AddChecked),
            Shape::Scalar(Ty::F64) => Some(ScalarOp::Add),
            Shape::Scalar(Ty::Int(_)) => return unsupported("`accumulate` of this integer type"),
            _ => None,
        };
        self.eager_accumulate(c, step, e)?;
        let acc = self.var(e.clone());
        self.zero_locals(&acc.locals);
        let started = self.local(I64);
        let out = self.list_new(e);
        let push = |me: &mut Self, v: Vec<Operand>| -> R<()> {
            let v = me.clone_value(v, e)?;
            me.append(&out, e, v);
            Ok(())
        };
        let has_init = self.scalar_op(ScalarOp::Eq, I64, vec![init[0].clone(), Operand::Int(0)]);
        let (yes, no) = self.branch(has_init);
        let join = self.block_new();
        self.cur = yes;
        let v = self.clone_value(init[1..].to_vec(), e)?;
        self.copy_to(&acc.locals, v);
        self.emit(Inst::Copy {
            dst: started,
            src: Operand::Int(1),
        });
        push(self, Self::ops(&acc))?;
        self.goto(join);
        self.cur = no;
        self.emit(Inst::Copy {
            dst: started,
            src: Operand::Int(0),
        });
        self.goto(join);
        self.each(n, |me, i| {
            let x = me.element(xs, i, e)?;
            let first = me.scalar_op(
                ScalarOp::Eq,
                I64,
                vec![Operand::Local(started), Operand::Int(0)],
            );
            let (first, rest) = me.branch(first);
            let next = me.block_new();
            me.cur = first;
            me.copy_to(&acc.locals, x.clone());
            me.emit(Inst::Copy {
                dst: started,
                src: Operand::Int(1),
            });
            me.goto(next);
            me.cur = rest;
            let cur = Self::ops(&acc);
            let has_f = me.scalar_op(ScalarOp::Eq, I64, vec![f[0].clone(), Operand::Int(0)]);
            let (call, plain) = me.branch(has_f);
            let joined = me.block_new();
            let r = me.var(e.clone());
            me.cur = call;
            let mut ops = vec![f[2].clone()];
            ops.extend(cur.clone());
            ops.extend(x.clone());
            let mut params = vec![Ty::Ptr];
            params.extend(e.tys());
            params.extend(e.tys());
            me.emit(Inst::CallIndirect {
                dst: r.locals.clone(),
                code: f[1].clone(),
                args: ops,
                params,
                ret: e.tys(),
            });
            me.goto(joined);
            me.cur = plain;
            match add {
                Some(op) => {
                    let ty = if op == ScalarOp::Add { Ty::F64 } else { I64 };
                    let sum = me.scalar_op(op, ty, vec![cur[0].clone(), x[0].clone()]);
                    me.copy_to(&r.locals, vec![sum]);
                    me.goto(joined);
                }
                None => {
                    me.finish(Term::Panic("value"));
                    me.cur = joined;
                }
            }
            me.glue(e, &cur);
            me.glue(e, &x);
            me.copy_to(&acc.locals, Self::ops(&r));
            me.goto(next);
            push(me, Self::ops(&acc))
        })?;
        if self.has_heap(e) {
            let any = self.scalar_op(
                ScalarOp::Eq,
                I64,
                vec![Operand::Local(started), Operand::Int(1)],
            );
            let (yes, no) = self.branch(any);
            let done = self.block_new();
            self.cur = yes;
            self.glue(e, &Self::ops(&acc));
            self.goto(done);
            self.cur = no;
            self.goto(done);
        }
        Ok(out)
    }

    /// Element `i` of the list block `l`, cloned.
    pub(super) fn element(&mut self, l: &Operand, i: Operand, e: &Shape) -> R<Vec<Operand>> {
        let at = self.elem_at(l.clone(), i, e);
        let v = self.read(&at, e);
        self.clone_value(v, e)
    }

    /// Whether an `int | None` argument holds an `int`, and its payload, valid only then.
    pub(super) fn int_opt(&mut self, a: &y::Atom) -> R<(Operand, Operand)> {
        let want = Shape::Sum(
            "Union".into(),
            vec![
                ("int".into(), vec![("value".into(), Shape::Scalar(I64))]),
                ("None".into(), vec![]),
            ],
        );
        let v = self.atom(a, &want)?;
        let some = self.scalar_op(ScalarOp::Eq, I64, vec![v[0].clone(), Operand::Int(0)]);
        Ok((some, v[1].clone()))
    }

    /// The payload of an `int | None` argument, or `none` for the `None`.
    pub(super) fn int_or(&mut self, a: &y::Atom, none: Operand) -> R<Operand> {
        let (some, v) = self.int_opt(a)?;
        let r = self.local(I64);
        let (yes, no) = self.branch(some);
        let join = self.block_new();
        self.cur = yes;
        self.emit(Inst::Copy { dst: r, src: v });
        self.goto(join);
        self.cur = no;
        self.emit(Inst::Copy { dst: r, src: none });
        self.goto(join);
        Ok(Operand::Local(r))
    }

    /// The list of `r`-element lists of `xs` that `kind` selects.
    pub(super) fn selections(
        &mut self,
        kind: i64,
        xs: &Operand,
        e: &Shape,
        n: Operand,
        r: Operand,
    ) -> R<Operand> {
        let sel = self.rt(
            RtFn::Select,
            Ty::Ptr,
            vec![Operand::Int(kind as i128), n, r.clone()],
        );
        let count = {
            let at = self.elem_at(sel.clone(), Operand::Int(0), &Shape::Scalar(I64));
            self.read(&at, &Shape::Scalar(I64)).remove(0)
        };
        let row_shape = Shape::List(Box::new(e.clone()));
        let out = self.list_new(&row_shape);
        self.each(count, |me, k| {
            let row = me.scalar_op(ScalarOp::MulChecked, I64, vec![k, r.clone()]);
            let row = me.scalar_op(ScalarOp::AddChecked, I64, vec![row, Operand::Int(1)]);
            let inner = me.list_new(e);
            me.each(r.clone(), |me, j| {
                let at = me.scalar_op(ScalarOp::AddChecked, I64, vec![row.clone(), j]);
                let at = me.elem_at(sel.clone(), at, &Shape::Scalar(I64));
                let idx = me.read(&at, &Shape::Scalar(I64)).remove(0);
                let x = me.element(xs, idx, e)?;
                me.append(&inner, e, x);
                Ok(())
            })?;
            me.append(&out, &row_shape, vec![inner]);
            Ok(())
        })?;
        self.free(RtFn::ListFree, sel);
        Ok(out)
    }

    pub(super) fn heap_call(&mut self, id: registry::Id, c: &y::Call, dst: Option<Var>) -> R<()> {
        let args = Self::value_args(c)?;
        let set = |me: &mut Self, v: Vec<Operand>| {
            if let Some(d) = &dst {
                me.copy_to(&d.locals.clone(), v);
            }
        };
        let hrt = |me: &mut Self, f: RtFn, args: Vec<Operand>| {
            me.emit(Inst::Rt { dst: None, f, args });
        };
        if id == id::STD_PRELUDE_HEAP {
            let [y::TArg::Type(t)] = c.targs.as_slice() else {
                return unsupported("`heap` without its element type");
            };
            let e = self.shape(t)?;
            let mut schema = String::new();
            self.key_schema(&e, &mut schema)?;
            let l = match args.as_slice() {
                [] => self.images_new(&e),
                [(conv, a)] => {
                    let (_, s) = self.atom_any(a)?;
                    if !matches!(s, Shape::List(_)) {
                        return unsupported("`heap` of a non-list");
                    }
                    let l = self.owned(conv, a, &s)?.remove(0);
                    self.restore(&l, &e, true);
                    let schema = self.lit(&schema);
                    hrt(self, RtFn::HeapFix, vec![l.clone(), schema]);
                    l
                }
                _ => return unsupported("`heap` with extra arguments"),
            };
            set(self, vec![l]);
            return Ok(());
        }
        let Some((_, h)) = args.first() else {
            return unsupported(format!("call of `{}`", c.path.join(".")));
        };
        let (mut v, s) = self.atom_any(h)?;
        let Shape::Heap(e) = s else {
            return unsupported("a `heap` call on a non-heap");
        };
        let l = v.remove(0);
        let mut schema = String::new();
        self.key_schema(&e, &mut schema)?;
        let w = e.width() as i128;
        match (id, &args[1..]) {
            (id::STD_COLLECTIONS_HEAP_LEN, []) => {
                let r = self.rt(RtFn::ListLen, I64, vec![l]);
                set(self, vec![r]);
            }
            (id::STD_COLLECTIONS_HEAP_PUSH, [(xc, x)]) => {
                let x = self.owned(xc, x, &e)?;
                let p = self.rt(
                    RtFn::ListPush,
                    Ty::Ptr,
                    vec![l.clone(), Operand::Int(8 * w)],
                );
                self.write(&At::Words(p, 0), x);
                let schema = self.lit(&schema);
                hrt(self, RtFn::HeapUp, vec![l, schema]);
            }
            (id::STD_COLLECTIONS_HEAP_POP, []) => {
                let out = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(w)]);
                let schema = self.lit(&schema);
                let ok = self.rt(RtFn::HeapPop, I64, vec![l, schema, out.clone()]);
                let empty = self.scalar_op(ScalarOp::Eq, I64, vec![ok, Operand::Int(0)]);
                let (bad, good) = self.branch(empty);
                self.cur = bad;
                self.finish(Term::Panic("bounds.pop_heap"));
                self.cur = good;
                let v = self.read(&At::Words(out.clone(), 0), &e);
                self.free(RtFn::EnvFree, out);
                set(self, v);
            }
            (id::STD_COLLECTIONS_HEAP_PEEK, []) => {
                let Some(d) = &dst else {
                    return Ok(());
                };
                let ds = d.shape.clone();
                let n = self.rt(RtFn::ListLen, I64, vec![l.clone()]);
                let empty = self.scalar_op(ScalarOp::Eq, I64, vec![n, Operand::Int(0)]);
                let (none, some) = self.branch(empty);
                let join = self.block_new();
                self.cur = none;
                set(self, Self::variant_value(&ds, "None", vec![]));
                self.goto(join);
                self.cur = some;
                let at = self.image_at(l, Operand::Int(0), &e);
                let top = self.read(&at, &e);
                let top = self.clone_value(top, &e)?;
                set(self, Self::variant_value(&ds, "Some", top));
                self.goto(join);
            }
            (id::STD_COLLECTIONS_HEAP_PUSHPOP, [(xc, x)]) => {
                let x = self.owned(xc, x, &e)?;
                let xb = self.key_buf(x);
                let out = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(w)]);
                let schema = self.lit(&schema);
                hrt(
                    self,
                    RtFn::HeapPushPop,
                    vec![l, schema, xb.clone(), out.clone()],
                );
                let v = self.read(&At::Words(out.clone(), 0), &e);
                self.free(RtFn::EnvFree, out);
                set(self, v);
            }
            (id::STD_COLLECTIONS_HEAP_INTO_SORTED, []) => {
                let (conv, h) = args[0];
                let l = self.owned(&conv, h, &Shape::Heap(e.clone()))?.remove(0);
                let schema = self.lit(&schema);
                hrt(self, RtFn::HeapSort, vec![l.clone(), schema]);
                self.restore(&l, &e, false);
                set(self, vec![l]);
            }
            _ => return unsupported(format!("call of `{}`", c.path.join("."))),
        }
        Ok(())
    }

    /// `set(xs)`: a map block of the distinct elements, keys only, in first-seen order.
    pub(super) fn set_of(&mut self, conv: &y::Conv, a: &y::Atom) -> R<Operand> {
        let (_, s) = self.atom_any(a)?;
        let Shape::List(e) = &s else {
            return unsupported("`set` of a non-list");
        };
        let mut schema = String::new();
        self.key_schema(e, &mut schema)?;
        let schema = self.lit(&schema);
        let m = self.rt(
            RtFn::MapNew,
            Ty::Ptr,
            vec![Operand::Int(e.width() as i128), Operand::Int(0), schema],
        );
        let xs = self.atom(a, &s)?[0].clone();
        let n = self.rt(RtFn::ListLen, I64, vec![xs.clone()]);
        self.each(n, |me, i| {
            let x = me.element(&xs, i, e)?;
            let buf = me.key_buf(x.clone());
            let p = me.rt(RtFn::MapFind, Ty::Ptr, vec![m.clone(), buf.clone()]);
            let missing = me.scalar_op(ScalarOp::Eq, I64, vec![p, Operand::Int(0)]);
            let (new, seen) = me.branch(missing);
            let join = me.block_new();
            me.cur = new;
            me.rt(RtFn::MapPush, Ty::Ptr, vec![m.clone(), buf.clone()]);
            me.goto(join);
            me.cur = seen;
            me.glue(e, &x);
            me.goto(join);
            me.cur = join;
            Ok(())
        })?;
        if matches!(conv, y::Conv::Sink) {
            self.glue(&s, &[xs]);
        }
        Ok(m)
    }

    /// `range(n)` / `range(lo, hi)` as a list; empty when `hi <= lo`.
    /// An `int | None` argument: whether it is `Some`, and the `int` it holds (meaningful only
    /// then).
    fn opt_int(&mut self, a: &y::Atom) -> R<(Operand, Operand)> {
        let opt = option(Shape::Scalar(I64));
        let v = self.atom(a, &opt)?;
        let (tag, at, _) = opt.variant("Some").expect("an option");
        let some = self.scalar_op(ScalarOp::Eq, I64, vec![v[0].clone(), Operand::Int(tag)]);
        Ok((some, v[at].clone()))
    }

    pub(super) fn range_list(&mut self, args: &[(y::Conv, &y::Atom)]) -> R<Operand> {
        let (lo, hi) = match args {
            [(_, a)] => (Operand::Int(0), self.scalar1(a)?),
            // `stop` is an `int | None`: `None` makes the one bound the stop, as `range(x)`.
            [(_, a), (_, b)] => {
                let x = self.scalar1(a)?;
                let (some, y) = self.opt_int(b)?;
                let lo = self.pick(some.clone(), x.clone(), Operand::Int(0));
                (lo, self.pick(some, y, x))
            }
            _ => return unsupported("`range` arity"),
        };
        let n = self.scalar_op(ScalarOp::SubChecked, I64, vec![hi, lo.clone()]);
        let out = self.list_new(&Shape::Scalar(I64));
        self.each(n, |me, i| {
            let x = me.scalar_op(ScalarOp::AddChecked, I64, vec![lo.clone(), i]);
            me.append(&out, &Shape::Scalar(I64), vec![x]);
            Ok(())
        })?;
        Ok(out)
    }

    /// `dict(pairs)`: later pairs overwrite earlier ones, keeping the first key's position.
    pub(super) fn dict_of(&mut self, conv: &y::Conv, a: &y::Atom) -> R<Operand> {
        let (_, s) = self.atom_any(a)?;
        let Shape::List(pair) = &s else {
            return unsupported("`dict` of a non-list");
        };
        let Shape::Tuple(kv) = &**pair else {
            return unsupported("`dict` of items that are not pairs");
        };
        let [k, e] = kv.as_slice() else {
            return unsupported("`dict` of items that are not pairs");
        };
        let kw = k.width();
        let mut schema = String::new();
        self.key_schema(k, &mut schema)?;
        let schema = self.lit(&schema);
        let m = self.rt(
            RtFn::MapNew,
            Ty::Ptr,
            vec![
                Operand::Int(kw as i128),
                Operand::Int(e.width() as i128),
                schema,
            ],
        );
        let xs = self.atom(a, &s)?[0].clone();
        let n = self.rt(RtFn::ListLen, I64, vec![xs.clone()]);
        self.each(n, |me, i| {
            let x = me.element(&xs, i, pair)?;
            let (key, val) = (x[..kw].to_vec(), x[kw..].to_vec());
            let buf = me.key_buf(key.clone());
            let p = me.rt(RtFn::MapFind, Ty::Ptr, vec![m.clone(), buf.clone()]);
            let missing = me.scalar_op(ScalarOp::Eq, I64, vec![p.clone(), Operand::Int(0)]);
            let (new, old) = me.branch(missing);
            let join = me.block_new();
            me.cur = new;
            let q = me.rt(RtFn::MapPush, Ty::Ptr, vec![m.clone(), buf.clone()]);
            me.write(&At::Words(q, 0), val.clone());
            me.goto(join);
            me.cur = old;
            me.glue(k, &key);
            let prev = me.read(&At::Words(p.clone(), 0), e);
            me.glue(e, &prev);
            me.write(&At::Words(p, 0), val);
            me.goto(join);
            Ok(())
        })?;
        if matches!(conv, y::Conv::Sink) {
            self.glue(&s, &[xs]);
        }
        Ok(m)
    }

    pub(super) fn dict_call(&mut self, id: registry::Id, c: &y::Call, dst: Option<Var>) -> R<()> {
        let args = Self::value_args(c)?;
        let set = |me: &mut Self, v: Vec<Operand>| {
            if let Some(d) = &dst {
                me.copy_to(&d.locals.clone(), v);
            }
        };
        if id == id::STD_DICT_NEW {
            let [y::TArg::Type(k), y::TArg::Type(e)] = c.targs.as_slice() else {
                return unsupported("`std.dict.new` without its key and value types");
            };
            let (k, e) = (self.shape(k)?, self.shape(e)?);
            let mut schema = String::new();
            self.key_schema(&k, &mut schema)?;
            let schema = self.lit(&schema);
            let r = self.rt(
                RtFn::MapNew,
                Ty::Ptr,
                vec![
                    Operand::Int(k.width() as i128),
                    Operand::Int(e.width() as i128),
                    schema,
                ],
            );
            set(self, vec![r]);
            return Ok(());
        }
        let Some((_, m)) = args.first() else {
            return unsupported(format!("call of `{}`", c.path.join(".")));
        };
        let map = *m;
        let (m, k, e) = self.map_arg(m)?;
        let kw = k.width() as u32;
        match (id, &args[1..]) {
            (id::STD_DICT_LEN, []) => {
                let r = self.rt(RtFn::MapLen, I64, vec![m]);
                set(self, vec![r]);
            }
            (id::STD_DICT_CONTAINS_KEY, [(_, name)]) => {
                let key = self.key_of(name, &k)?;
                let p = self.entry_of(map, name, &m, &key);
                let r = self.scalar_op(ScalarOp::Ne, I64, vec![p, Operand::Int(0)]);
                set(self, vec![r]);
            }
            (id::STD_DICT_INDEX, [(_, name)]) => {
                let ty = Self::key_type(c)?;
                let key = self.key_of(name, &k)?;
                let p = self.entry_of(map, name, &m, &key);
                let none = self.scalar_op(ScalarOp::Eq, I64, vec![p.clone(), Operand::Int(0)]);
                let (missing, present) = self.branch(none);
                self.cur = missing;
                // The runtime panics showing the key as its static type says (R884); the term is
                // not reached.
                let key = self.key_made(name, key);
                let buf = self.key_buf(key.clone());
                let [ty, shown, code] = self.missing_key_operands(&key, &k, &ty)?;
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::MapMissing,
                    args: vec![m, buf.clone(), ty, shown, code],
                });
                self.finish(Term::Panic("bounds"));
                self.cur = present;
                let v = self.read(&At::Words(p, 0), &e);
                let v = self.clone_value(v, &e)?;
                set(self, v);
            }
            (id::STD_DICT_GET, [(_, key)]) => {
                let Some(d) = &dst else {
                    return Ok(());
                };
                let ds = d.shape.clone();
                let key = self.atom(key, &k)?;
                let buf = self.key_buf(key);
                let p = self.rt(RtFn::MapFind, Ty::Ptr, vec![m, buf.clone()]);
                let missing = self.scalar_op(ScalarOp::Eq, I64, vec![p.clone(), Operand::Int(0)]);
                let (none, some) = self.branch(missing);
                let join = self.block_new();
                self.cur = none;
                set(self, Self::variant_value(&ds, "None", vec![]));
                self.goto(join);
                self.cur = some;
                let v = self.read(&At::Words(p, 0), &e);
                let v = self.clone_value(v, &e)?;
                set(self, Self::variant_value(&ds, "Some", v));
                self.goto(join);
            }
            (id::STD_DICT_INSERT | id::STD_DICT_SETDEFAULT, [(kc, name), (vc, val)]) => {
                let lent = matches!(name, y::Atom::Name(n, _) if self.keys.lent.contains_key(n));
                let key = if lent {
                    self.key_of(name, &k)?
                } else {
                    self.owned(kc, name, &k)?
                };
                let val = self.owned(vc, val, &e)?;
                let p = self.entry_of(map, name, &m, &key);
                let missing = self.scalar_op(ScalarOp::Eq, I64, vec![p.clone(), Operand::Int(0)]);
                let (new, old) = self.branch(missing);
                let join = self.block_new();
                self.cur = new;
                let own = if self.part(name).is_some() {
                    self.key_made(name, Vec::new())
                } else if lent {
                    self.clone_value(key.clone(), &k)?
                } else {
                    key.clone()
                };
                let buf = self.key_buf(own);
                let q = self.rt(RtFn::MapPush, Ty::Ptr, vec![m, buf.clone()]);
                self.write(&At::Words(q.clone(), 0), val.clone());
                self.added(map, name, &q);
                if id == id::STD_DICT_SETDEFAULT {
                    let v = self.read(&At::Words(q, 0), &e);
                    let v = self.clone_value(v, &e)?;
                    set(self, v);
                }
                self.goto(join);
                self.cur = old;
                if !lent {
                    self.glue(&k, &key);
                }
                if id == id::STD_DICT_SETDEFAULT {
                    self.glue(&e, &val);
                    let v = self.read(&At::Words(p, 0), &e);
                    let v = self.clone_value(v, &e)?;
                    set(self, v);
                } else {
                    let prev = self.read(&At::Words(p.clone(), 0), &e);
                    self.glue(&e, &prev);
                    self.write(&At::Words(p, 0), val);
                }
                self.goto(join);
            }
            (id::STD_DICT_REMOVE, [(_, key)]) => {
                let key = self.atom(key, &k)?;
                let buf = self.key_buf(key);
                let out = self.rt(
                    RtFn::Alloc,
                    Ty::Ptr,
                    vec![Operand::Int(i128::from(kw) + e.width() as i128)],
                );
                let r = self.rt(RtFn::MapRemove, I64, vec![m, buf.clone(), out.clone()]);
                let ds = dst.as_ref().map(|d| d.shape.clone());
                let missing = self.scalar_op(ScalarOp::Eq, I64, vec![r, Operand::Int(0)]);
                let (none, some) = self.branch(missing);
                let join = self.block_new();
                self.cur = none;
                if let Some(ds) = &ds {
                    set(self, Self::variant_value(ds, "None", vec![]));
                }
                self.goto(join);
                self.cur = some;
                let kv = self.read(&At::Words(out.clone(), 0), &k);
                self.glue(&k, &kv);
                let v = self.read(&At::Words(out.clone(), kw), &e);
                match &ds {
                    Some(ds) => set(self, Self::variant_value(ds, "Some", v)),
                    None => self.glue(&e, &v),
                }
                self.goto(join);
                self.free(RtFn::EnvFree, out);
            }
            (
                id::STD_DICT_ITEMS | id::STD_DICT_KEYS | id::STD_DICT_VALUES | id::STD_DICT_ITER,
                [],
            ) => {
                let (take_k, take_v) = match id {
                    id::STD_DICT_ITEMS => (true, true),
                    // A dict iterates its keys (17.3).
                    id::STD_DICT_KEYS | id::STD_DICT_ITER => (true, false),
                    _ => (false, true),
                };
                let item = match (take_k, take_v) {
                    (true, true) => Shape::Tuple(vec![k.clone(), e.clone()]),
                    (true, false) => k.clone(),
                    _ => e.clone(),
                };
                let l = self.list_new(&item);
                let n = self.rt(RtFn::MapLen, I64, vec![m.clone()]);
                self.each(n, |me, i| {
                    let at = me.rt(RtFn::MapAt, Ty::Ptr, vec![m.clone(), i]);
                    let mut x = Vec::new();
                    if take_k {
                        let kv = me.read(&At::Words(at.clone(), 0), &k);
                        x.extend(me.clone_value(kv, &k)?);
                    }
                    if take_v {
                        let ev = me.read(&At::Words(at, kw), &e);
                        x.extend(me.clone_value(ev, &e)?);
                    }
                    me.append(&l, &item, x);
                    Ok(())
                })?;
                set(self, vec![l]);
            }
            _ => return unsupported(format!("call of `{}`", c.path.join("."))),
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    /// `rt.list_at` carries the element's size, the operand native code indexes by (#3345): 16
    /// for a record of two `i64`, 8 for an `i64`.
    #[test]
    fn list_access_names_the_element_width() {
        let src = "module t\nrecord P { pub a: i64, pub b: i64 }\npub fn main(cap io: Io) -> Unit {\n    var xs: List[P] = std.list.new[P]()\n    let p: P = P { a: 1, b: 2 }\n    std.list.append[P](inout xs, sink p)\n    let q: P = xs[0]\n    var ns: List[i64] = std.list.new[i64]()\n    std.list.append[i64](inout ns, sink 3)\n    let n: i64 = ns[0]\n    let a: i64 = q.b\n    let s: Str = std.fmt.show[i64](let a)\n    let t: Str = std.fmt.show[i64](let n)\n    std.io.print(cap io, let s)\n    std.io.print(cap io, let t)\n    ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let text = crate::lower(&m.unwrap()).expect("lowers").to_string();
        let widths: Vec<&str> = text
            .lines()
            .filter_map(|l| l.split_once("rt.list_at(")?.1.split_once(')'))
            .filter_map(|(args, _)| args.rsplit(", ").next())
            .collect();
        assert_eq!(widths, ["16", "8", "8"], "{text}");
    }
}
