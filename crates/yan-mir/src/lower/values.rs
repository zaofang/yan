use super::view::U8;
use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// Defines `ls` on every path, for locals the validator cannot see a guard write before a read.
    pub(super) fn zero_locals(&mut self, ls: &[Local]) {
        for l in ls {
            let src = zero(self.locals[*l as usize]);
            self.emit(Inst::Copy { dst: *l, src });
        }
    }

    pub(super) fn show_fields(
        &mut self,
        name: &str,
        v: &[Operand],
        fs: &[(String, Shape)],
    ) -> R<Operand> {
        // An instance `Box[i64]` shows as `Box`, as in the interpreter.
        let name = name.split('[').next().unwrap_or(name);
        let mut parts = vec![self.lit(&format!("{name}("))];
        let mut at = 0;
        for (i, (n, s)) in fs.iter().enumerate() {
            let sep = if i > 0 { ", " } else { "" };
            parts.push(self.lit(&format!("{sep}{n}=")));
            let w = s.width();
            parts.push(self.show(&v[at..at + w], s, true)?);
            at += w;
        }
        parts.push(self.lit(")"));
        Ok(self.concat(parts))
    }

    /// The field `f` of the aggregate `shape` at `at`.
    pub(super) fn field_at(&mut self, at: At, shape: &Shape, f: &str) -> R<(At, Shape)> {
        let Some((_, start, s)) = shape
            .fields()
            .and_then(|fs| fs.into_iter().find(|(n, ..)| n == f))
        else {
            return unsupported(format!("field `{f}`"));
        };
        Ok(self.sub_at(at, start, s.clone()))
    }

    /// The value of the `Option` `shape` at `at`, in its place, after checking that there is one.
    fn payload_at(&mut self, at: At, shape: &Shape) -> R<(At, Shape)> {
        let Some((some, start, [(_, s)])) =
            (shape.variant("Some")).map(|(tag, start, fs)| (tag, start, fs.as_slice()))
        else {
            return unsupported("the field `value` of a sum that is no `Option`");
        };
        let s = s.clone();
        let (tag_at, tag_shape) = self.sub_at(at.clone(), 0, Shape::Scalar(I64));
        let tag = self.read(&tag_at, &tag_shape).remove(0);
        let has = self.scalar_op(ScalarOp::Eq, I64, vec![tag, Operand::Int(some)]);
        self.check_fields(has, "unreachable.no_value", Vec::new());
        Ok(self.sub_at(at, start, s))
    }

    /// The `s` that starts `start` slots into the aggregate at `at`. A boxed one is the value in
    /// its box, changed there in place.
    pub(super) fn sub_at(&mut self, at: At, start: usize, s: Shape) -> (At, Shape) {
        let at = at.part(start, s.width());
        if let Shape::Boxed(k) = &s {
            let p = self.read(&at, &s).remove(0);
            return (At::Words(p, 0), k.get().clone());
        }
        (at, s)
    }

    pub(super) fn place(&mut self, p: &y::Place) -> R<(At, Shape)> {
        self.place_as(p, false)
    }

    /// [`Self::place`] of an assignment's target: an element of a view is its list slot, where
    /// a write lands, not a copy of its value.
    pub(super) fn place_to_write(&mut self, p: &y::Place) -> R<(At, Shape)> {
        self.place_as(p, true)
    }

    fn place_as(&mut self, p: &y::Place, write: bool) -> R<(At, Shape)> {
        let root = self.name(&p.root)?.clone();
        let mut at = At::Reg(root.locals);
        let mut shape = root.shape;
        for (depth, proj) in p.projs.iter().enumerate() {
            match proj {
                y::Proj::Entry(k, t) => {
                    let named = (depth == 0).then(|| y::Atom::Name(p.root.clone(), p.root_span));
                    let ty = yan_core::type_text(t);
                    (at, shape) = self.entry_at(named.as_ref(), (&at, &shape), k, &ty)?;
                }
                y::Proj::Field(f, _)
                    if f == "value" && matches!(shape, Shape::Guard(_) | Shape::Mutex(_)) =>
                {
                    let (Shape::Guard(inner) | Shape::Mutex(inner)) = shape.clone() else {
                        unreachable!("matched")
                    };
                    let p = self.read(&at, &shape).remove(0);
                    at = At::Words(p, super::mutex::VALUE);
                    shape = *inner;
                }
                y::Proj::Field(f, _) if f == "value" && matches!(shape, Shape::Sum(..)) => {
                    (at, shape) = self.payload_at(at, &shape)?;
                }
                y::Proj::Field(f, _) => (at, shape) = self.field_at(at, &shape, f)?,
                y::Proj::Index(i) => {
                    if matches!(shape, Shape::Bytes | Shape::ByteArray) {
                        let b = self.read(&at, &shape).remove(0);
                        let i = self.scalar1(i)?;
                        at = self.byte_at(b, i);
                        shape = Shape::Scalar(U8);
                        continue;
                    }
                    // A sorted set is its one list of items.
                    if self.types.built_in(&shape) == Some("SortedSet")
                        && let Shape::Rec(_, fs) = &shape
                        && let [(_, inner)] = fs.as_slice()
                    {
                        shape = inner.clone();
                    }
                    if let Shape::View(e) = &shape {
                        let e = (**e).clone();
                        let v = self.read(&at, &shape);
                        let i = self.scalar1(i)?;
                        at = if write {
                            self.view_slot(&v, i, &e)
                        } else {
                            self.view_elem(&v, i, &e)
                        };
                        shape = e;
                        continue;
                    }
                    let (Shape::List(e) | Shape::Deque(e)) = shape.clone() else {
                        return unsupported("indexing a non-list");
                    };
                    let list = self.read(&at, &shape).remove(0);
                    let i = self.scalar1(i)?;
                    at = self.item_at(list, i, &shape);
                    shape = *e;
                }
            }
        }
        Ok((at, shape))
    }

    /// Whether dropping a value of shape `s` does anything: it owns blocks, or a value whose type
    /// has its own `Drop`.
    pub(super) fn has_heap(&self, s: &Shape) -> bool {
        if self.custom_drop(s).is_some() {
            return true;
        }
        match s {
            Shape::Scalar(_)
            | Shape::Char
            | Shape::Actor(_)
            | Shape::Ptr
            | Shape::Ref(_)
            | Shape::View(_)
            | Shape::StrView => false,
            Shape::Atomic(_)
            | Shape::Mutex(_)
            | Shape::Once(_)
            | Shape::Lazy(_)
            | Shape::Cell(_)
            | Shape::Uninit(_)
            | Shape::Guard(_) => true,
            Shape::Str
            | Shape::Bytes
            | Shape::ByteArray
            | Shape::BigInt
            | Shape::Path
            | Shape::WinPath
            | Shape::List(_)
            | Shape::Map(..)
            | Shape::Heap(_)
            | Shape::Deque(_)
            | Shape::Fn(..)
            | Shape::Chan(..)
            | Shape::Arena
            | Shape::Set(_) => true,
            // A type recurs only behind a block.
            Shape::Named(_) | Shape::Boxed(_) => true,
            Shape::Rec(_, fs) => fs.iter().any(|(_, s)| self.has_heap(s)),
            Shape::Tuple(ss) => ss.iter().any(|s| self.has_heap(s)),
            Shape::Sum(_, vs) => vs
                .iter()
                .flat_map(|(_, fs)| fs)
                .any(|(_, s)| self.has_heap(s)),
        }
    }

    /// Intern the canonical Core type without relying on a layout hash.
    pub(super) fn chan_layout(&self, ty: &str) -> Operand {
        let mut mono = self.mono.borrow_mut();
        let next = mono.chan_layouts.len();
        Operand::Int(*mono.chan_layouts.entry(ty.to_owned()).or_insert(next) as i128)
    }

    pub(super) fn chan_endpoint(&self, shape: &Shape, ty: &str, sender: bool) -> R<()> {
        if matches!(shape, Shape::Chan(_, kind, elem) if *kind == sender && elem == ty) {
            Ok(())
        } else {
            unsupported("a channel endpoint whose type does not match the operation")
        }
    }

    /// A channel payload must have the expected representation before we allocate or copy it.
    pub(super) fn chan_payload(&mut self, arg: &y::Atom, expected: &Shape) -> R<Vec<Operand>> {
        let compatible = match arg {
            y::Atom::Name(name, _) => self.names.get(name).map_or_else(
                || expected.variant(name).is_some(),
                |local| &local.shape == expected,
            ),
            y::Atom::Lit(literal, _) => {
                if let Some(slots) = time::wide_lit(literal, expected)? {
                    return Ok(slots);
                }
                match literal {
                    y::Literal::Int(_) => matches!(expected, Shape::Scalar(Ty::Int(_) | Ty::F64)),
                    y::Literal::Float(_) => *expected == Shape::Scalar(Ty::F64),
                    y::Literal::Bool(_) => *expected == Shape::Scalar(Ty::Bool),
                    y::Literal::Unit => *expected == Shape::Scalar(Ty::Unit),
                    y::Literal::Str(_) => *expected == Shape::Str,
                    y::Literal::Char(_) => *expected == Shape::Char,
                }
            }
        };
        if !compatible {
            return unsupported("a channel payload whose type does not match the sender");
        }
        let slots = self.atom(arg, expected)?;
        if slots.len() != expected.width() {
            return unsupported("a channel payload whose width does not match the sender");
        }
        Ok(slots)
    }

    /// Check the received value's destination before reading any slots with its drop layout.
    pub(super) fn chan_out(&self, dst: &Shape, variant: &str, expected: &Shape) -> R<()> {
        let received = dst
            .variant("Ok")
            .and_then(|(_, _, fields)| fields.first())
            .and_then(|(_, value)| value.variant(variant))
            .and_then(|(_, _, fields)| fields.first());
        if received.is_some_and(|(_, shape)| shape == expected) {
            Ok(())
        } else {
            unsupported("a channel result whose payload type does not match the receiver")
        }
    }

    /// Build the sender handle without disturbing the low select-arm bits.
    pub(super) fn chan_sender(&mut self, receiver: Operand) -> Operand {
        self.scalar_op(
            ScalarOp::AddChecked,
            I64,
            vec![receiver, Operand::Int(i128::from(yan_rt::chan::SENDER))],
        )
    }

    /// Run drop glue on each element still queued on channel `ch` when this is its last end.
    fn chan_drain(&mut self, ch: &Operand, e: &Shape, ty: &str, sender: bool) {
        let out = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(e.width() as i128)]);
        let head = self.block_new();
        self.goto(head);
        let got = self.rt(
            RtFn::ChanDrain,
            I64,
            vec![
                ch.clone(),
                out.clone(),
                Operand::Int(e.width() as i128),
                self.chan_layout(ty),
                Operand::Int(i128::from(sender)),
            ],
        );
        let (body, exit) = self.branch(got);
        self.cur = body;
        let ev = self.read(&At::Words(out.clone(), 0), e);
        self.glue(e, &ev);
        self.finish(Term::Jump(head));
        self.cur = exit;
        self.free(RtFn::EnvFree, out);
    }

    /// Drop glue (5.4): free the blocks of the value `v` of shape `s`, fields in declaration
    /// order. A closure's captures block is freed, not the values it captured.
    pub(super) fn glue(&mut self, s: &Shape, v: &[Operand]) {
        if !self.has_heap(s) {
            return;
        }
        if self.outlined(s) {
            self.walk_shape(knot::Walk::Drop, s, v);
            return;
        }
        self.glue_body(s, v);
    }

    /// What the type of shape `s` itself runs when it drops (5.4).
    pub(super) fn custom_drop(&self, s: &Shape) -> Option<DropBody> {
        match s {
            Shape::Rec(ty, _) | Shape::Sum(ty, _) => self.mono.borrow().drops.get(ty).cloned(),
            _ => None,
        }
    }

    /// `glue` of `s` with its own type expanded and the types it holds called. A type's own `drop`
    /// runs first, on the whole value; the fields it leaves are dropped after it.
    pub(super) fn glue_body(&mut self, s: &Shape, v: &[Operand]) {
        if !self.has_heap(s) {
            return;
        }
        let left;
        let mut v = v;
        if let Some(DropBody::Extern(free)) = self.custom_drop(s) {
            return self.free_owned(&free, v[0].clone());
        }
        if let Some(DropBody::Def(def)) = self.custom_drop(s) {
            let func = (self.mono.borrow_mut()).instance(self.types, def);
            let func = func.expect("a `drop` takes the value it belongs to");
            let sig = self.sig(func);
            let mut dst = self.var(sig.ret.clone()).locals;
            let args = v.to_vec();
            // A `drop(let self)` leaves the value as it was.
            if !sig.inout().is_empty() {
                let after = self.var(s.clone());
                dst.extend(&after.locals);
                left = Self::ops(&after);
                v = &left;
            }
            self.emit(Inst::Call { dst, func, args });
        }
        match s {
            Shape::Scalar(_)
            | Shape::Char
            | Shape::Actor(_)
            | Shape::Ptr
            | Shape::Ref(_)
            | Shape::View(_)
            | Shape::StrView => {}
            Shape::Arena => self.free(RtFn::ArenaFree, v[0].clone()),
            Shape::Atomic(_) | Shape::Uninit(_) => self.free(RtFn::EnvFree, v[0].clone()),
            Shape::Cell(e) => {
                let x = self.storage_out(&v[0], e);
                self.glue(e, &x);
            }
            Shape::Mutex(inner) => self.mutex_glue(inner, v[0].clone()),
            Shape::Once(inner) => self.once_glue(inner, false, v[0].clone()),
            Shape::Lazy(inner) => self.once_glue(inner, true, v[0].clone()),
            Shape::Guard(_) => self.unlock(v[0].clone()),
            Shape::Named(k) => {
                self.walk_call(knot::Walk::Drop, k, v);
            }
            Shape::Boxed(k) => {
                let x = self.unbox(k, &v[0]);
                self.walk_call(knot::Walk::Drop, k, &x);
                self.free(RtFn::EnvFree, v[0].clone());
            }
            Shape::Fn(..) => self.free(RtFn::EnvFree, v[1].clone()),
            Shape::Str | Shape::Path | Shape::WinPath => self.free(RtFn::StrFree, v[0].clone()),
            Shape::Bytes | Shape::ByteArray | Shape::BigInt => {
                self.free(RtFn::BytesFree, v[0].clone())
            }
            Shape::Chan(e, sender, ty) => {
                if self.has_heap(e) {
                    self.chan_drain(&v[0], e, ty, *sender);
                }
                let f = if *sender {
                    RtFn::ChanDropSender
                } else {
                    RtFn::ChanDrop
                };
                self.emit(Inst::Rt {
                    dst: None,
                    f,
                    args: vec![v[0].clone(), self.chan_layout(ty)],
                })
            }
            Shape::List(e) | Shape::Heap(e) | Shape::Deque(e) => {
                if self.has_heap(e) {
                    let list = v[0].clone();
                    let n = self.rt(RtFn::ListLen, I64, vec![list.clone()]);
                    let i = self.local(I64);
                    self.emit(Inst::Copy {
                        dst: i,
                        src: Operand::Int(0),
                    });
                    let head = self.block_new();
                    self.goto(head);
                    let done = self.scalar_op(ScalarOp::Ge, I64, vec![Operand::Local(i), n]);
                    let (exit, body) = self.branch(done);
                    self.cur = body;
                    let at = self.item_at(list, Operand::Local(i), s);
                    let ev = self.read(&at, e);
                    self.glue(e, &ev);
                    let next = self.scalar_op(
                        ScalarOp::AddChecked,
                        I64,
                        vec![Operand::Local(i), Operand::Int(1)],
                    );
                    self.emit(Inst::Copy { dst: i, src: next });
                    self.finish(Term::Jump(head));
                    self.cur = exit;
                }
                self.free(RtFn::ListFree, v[0].clone());
            }
            Shape::Set(k) => self.glue(&Self::set_map(k), v),
            Shape::Map(k, e) => {
                let m = v[0].clone();
                let n = self.rt(RtFn::MapLen, I64, vec![m.clone()]);
                self.each(n, |me, i| {
                    let at = me.rt(RtFn::MapAt, Ty::Ptr, vec![m.clone(), i]);
                    let kv = me.read(&At::Words(at.clone(), 0), k);
                    me.glue(k, &kv);
                    let ev = me.read(&At::Words(at, k.width() as u32), e);
                    me.glue(e, &ev);
                    Ok(())
                })
                .expect("glue does not fail");
                self.free(RtFn::MapFree, m);
            }
            Shape::Rec(..) | Shape::Tuple(_) => {
                for (_, at, fs) in s.fields().expect("an aggregate") {
                    self.glue(fs, &v[at..at + fs.width()]);
                }
            }
            Shape::Sum(_, vs) => {
                let Operand::Local(tag) = v[0] else {
                    unreachable!("a sum's tag is a local")
                };
                let join = self.block_new();
                let arms: Vec<BlockId> = vs.iter().map(|_| self.block_new()).collect();
                self.switch(tag, arms.clone());
                let mut at = 1;
                for (arm, (_, fs)) in arms.into_iter().zip(vs) {
                    self.cur = arm;
                    for (_, fs) in fs {
                        let w = fs.width();
                        self.glue(fs, &v[at..at + w]);
                        at += w;
                    }
                    self.finish(Term::Jump(join));
                }
                self.cur = join;
            }
        }
    }

    /// A channel or actor operation; one that parks suspends its task and runs again when the
    /// task resumes. It can park inside a task, or anywhere in a coroutine variant (`co`). One
    /// that cannot park runs the actor message yan-rt hands back, then runs again (RFC 0056 D4).
    /// Its status: 0, or 2 when the task is cancelled (9.4), or an actor operation's own.
    pub(super) fn blocking(&mut self, f: RtFn, mut args: Vec<Operand>) -> Operand {
        args.push(Operand::Int(i128::from(self.in_task())));
        let op = self.block_new();
        self.goto(op);
        let st = self.rt(f, I64, args);
        let parked = self.scalar_op(ScalarOp::Eq, I64, vec![st.clone(), Operand::Int(1)]);
        let (suspend, on) = self.branch(parked);
        self.cur = suspend;
        self.finish(Term::Suspend { resume: op });
        self.cur = on;
        let work = self.scalar_op(
            ScalarOp::Eq,
            I64,
            vec![st.clone(), Operand::Int(actor::WORK)],
        );
        let (run, on) = self.branch(work);
        self.cur = run;
        self.run_message();
        self.goto(op);
        self.cur = on;
        st
    }

    /// `dst` of a channel operation with status `st`: `Ok` of what `ok` reads, or
    /// `Err(Cancelled)`.
    pub(super) fn chan_result(
        &mut self,
        dst: &Var,
        st: Operand,
        ok: impl FnOnce(&mut Self) -> Vec<Operand>,
    ) -> R<()> {
        self.chan_result_with(dst, st, false, ok)
    }

    /// As [`Self::chan_result`]; with `closed`, status 3 is the receive of a closed channel,
    /// `Ok(None)`, and `ok` yields the `Some` payload.
    pub(super) fn chan_result_with(
        &mut self,
        dst: &Var,
        st: Operand,
        closed: bool,
        ok: impl FnOnce(&mut Self) -> Vec<Operand>,
    ) -> R<()> {
        let Some((_, _, efs)) = dst.shape.variant("Err") else {
            return unsupported("a channel operation without its failure");
        };
        let e = &efs[0].1;
        let join = self.block_new();
        for (bare, status) in [("Cancelled", 2), ("Timeout", 5)] {
            let name = &*self.std_name("error", bare);
            let v = match e {
                Shape::Rec(n, fs) if n == name && fs.is_empty() => Vec::new(),
                Shape::Sum(_, _) if e.variant(name).is_some() => {
                    Self::variant_value(e, name, Vec::new())
                }
                _ if bare == "Cancelled" => {
                    return unsupported("a channel failure without `Cancelled`");
                }
                _ => continue,
            };
            let err = Self::variant_value(&dst.shape, "Err", v);
            let hit = self.scalar_op(ScalarOp::Eq, I64, vec![st.clone(), Operand::Int(status)]);
            let (c, o) = self.branch(hit);
            self.cur = c;
            self.copy_to(&dst.locals, err);
            self.goto(join);
            self.cur = o;
        }
        if closed {
            let Some((_, _, ofs)) = dst.shape.variant("Ok") else {
                return unsupported("a receive without its value");
            };
            let opt = ofs[0].1.clone();
            let shut = self.scalar_op(ScalarOp::Eq, I64, vec![st, Operand::Int(3)]);
            let (n, s) = self.branch(shut);
            self.cur = n;
            let none = Self::variant_value(&opt, "None", Vec::new());
            let none = Self::variant_value(&dst.shape, "Ok", none);
            self.copy_to(&dst.locals, none);
            self.goto(join);
            self.cur = s;
            let some = Self::variant_value(&opt, "Some", ok(self));
            let v = Self::variant_value(&dst.shape, "Ok", some);
            self.copy_to(&dst.locals, v);
            self.goto(join);
            return Ok(());
        }
        let v = ok(self);
        let v = Self::variant_value(&dst.shape, "Ok", v);
        self.copy_to(&dst.locals, v);
        self.goto(join);
        Ok(())
    }

    /// The channel of the `Sender` atom `tx`; one `close` ended is a `contract` panic (9.5).
    pub(super) fn open_sender(&mut self, tx: &y::Atom) -> R<Operand> {
        let ch = self.scalar1(tx)?;
        let closed = self.scalar_op(ScalarOp::Eq, I64, vec![ch.clone(), Operand::Int(0)]);
        let (bad, good) = self.branch(closed);
        self.cur = bad;
        self.finish(Term::Panic("contract.sender_closed"));
        self.cur = good;
        Ok(ch)
    }

    /// `dst` of a `try_send` with status `st`: `Ok`, or the failure its status means: 2
    /// `Cancelled`, 4 `Full[T]` carrying back the unsent `payload`, which the channel did not take.
    pub(super) fn try_send_result(
        &mut self,
        dst: &Var,
        st: Operand,
        payload: Vec<Operand>,
    ) -> R<()> {
        let Some((_, _, efs)) = dst.shape.variant("Err") else {
            return unsupported("a channel operation without its failure");
        };
        let e = efs[0].1.clone();
        let join = self.block_new();
        // std.chan's `Full[T]`, its copy's beside a module's own `Full` (#4145).
        let full = format!("{}[", self.std_name("chan", "Full"));
        let full = match &e {
            Shape::Sum(_, vs) => vs.iter().map(|(n, _)| n).find(|n| n.starts_with(&full)),
            _ => None,
        }
        .cloned();
        for (k, name, payload) in [
            (2, self.std_name("error", "Cancelled"), Vec::new()),
            (4, full.unwrap_or_default(), payload),
        ] {
            let Some(v) = Self::failure(&e, &name, payload) else {
                continue;
            };
            let (this, next) = self.branch_eq(st.clone(), k);
            self.cur = this;
            let v = Self::variant_value(&dst.shape, "Err", v);
            self.copy_to(&dst.locals, v);
            self.goto(join);
            self.cur = next;
        }
        let v = Self::variant_value(&dst.shape, "Ok", Vec::new());
        self.copy_to(&dst.locals, v);
        self.goto(join);
        self.cur = join;
        Ok(())
    }

    /// `TryRecv[t]`, declared in `std.chan`.
    pub(super) fn try_recv_shape(&self, t: &y::Type) -> R<Shape> {
        self.shape(&y::Type::Named(y::Named {
            path: vec!["TryRecv".into()],
            args: vec![y::TArg::Type(t.clone())],
        }))
    }

    /// The `Result[TryRecv[T], Cancelled]` of a `try_recv` that returned status `st`: 2 cancelled,
    /// 3 closed, 4 empty, else `ok` yields the received value.
    pub(super) fn try_recv_result(
        &mut self,
        dst: &Var,
        st: Operand,
        ok: impl FnOnce(&mut Self) -> Vec<Operand>,
    ) -> R<()> {
        let (Some((_, _, efs)), Some((_, _, ofs))) =
            (dst.shape.variant("Err"), dst.shape.variant("Ok"))
        else {
            return unsupported("`try_recv` without its result");
        };
        let (e, t) = (efs[0].1.clone(), ofs[0].1.clone());
        let Some(cancelled) = Self::failure(&e, &self.std_name("error", "Cancelled"), Vec::new())
        else {
            return unsupported("a channel failure without `Cancelled`");
        };
        let join = self.block_new();
        let (this, next) = self.branch_eq(st.clone(), 2);
        self.cur = this;
        let v = Self::variant_value(&dst.shape, "Err", cancelled);
        self.copy_to(&dst.locals, v);
        self.goto(join);
        self.cur = next;
        for (k, name) in [(3, "Closed"), (4, "Empty")] {
            let (this, next) = self.branch_eq(st.clone(), k);
            self.cur = this;
            let v = Self::variant_value(&t, name, Vec::new());
            let v = Self::variant_value(&dst.shape, "Ok", v);
            self.copy_to(&dst.locals, v);
            self.goto(join);
            self.cur = next;
        }
        let got = ok(self);
        let v = Self::variant_value(&t, "Got", got);
        let v = Self::variant_value(&dst.shape, "Ok", v);
        self.copy_to(&dst.locals, v);
        self.goto(join);
        self.cur = join;
        Ok(())
    }

    pub(super) fn free(&mut self, f: RtFn, block: Operand) {
        self.emit(Inst::Rt {
            dst: None,
            f,
            args: vec![block],
        });
    }

    pub(super) fn read(&mut self, at: &At, s: &Shape) -> Vec<Operand> {
        match at {
            At::Reg(ls) => ls.iter().map(|l| Operand::Local(*l)).collect(),
            At::Words(p, word) => self.load(p, (*word..).map(Cell::word), s),
            At::Mem(p, spots) => self.load_spots(p, spots, s),
            At::Byte { block, kind, k } => {
                let at = self.run_at(&[block.clone(), kind.clone()], k.clone(), s);
                self.read(&at, s)
            }
        }
    }

    pub(super) fn write(&mut self, at: &At, v: Vec<Operand>) {
        match at {
            At::Reg(ls) => self.copy_to(&ls.clone(), v),
            At::Words(p, word) => self.store(p, (*word..).map(Cell::word), v),
            At::Mem(p, spots) => self.store_spots(p, spots, v),
            At::Byte { block, kind, k } => self.write_byte(block, kind, k, v),
        }
    }

    /// The slots of an `s` in the block at `p`, one a cell; a slot of no bytes is `()`.
    pub(super) fn load(
        &mut self,
        p: &Operand,
        cells: impl Iterator<Item = Cell>,
        s: &Shape,
    ) -> Vec<Operand> {
        let slots = s.tys().into_iter().zip(cells);
        slots
            .map(|(t, at)| {
                if at.size == 0 {
                    return Operand::Unit;
                }
                let dst = self.local(t);
                let ptr = p.clone();
                self.emit(Inst::Load { dst, ptr, at });
                Operand::Local(dst)
            })
            .collect()
    }

    pub(super) fn store(
        &mut self,
        p: &Operand,
        cells: impl Iterator<Item = Cell>,
        v: Vec<Operand>,
    ) {
        for (src, at) in v.into_iter().zip(cells).filter(|(_, at)| at.size > 0) {
            let ptr = p.clone();
            self.emit(Inst::Store { ptr, at, src });
        }
    }

    /// The value of `r`, of type `want`.
    pub(super) fn value(&mut self, r: &'m y::Rhs, want: &Shape) -> R<Vec<Operand>> {
        match r {
            y::Rhs::Atom(a) => self.atom(a, want),
            y::Rhs::Call(c) => {
                let v = self.var(want.clone());
                let ops = Self::ops(&v);
                self.call(c, Some(v))?;
                Ok(ops)
            }
            // A newtype has its base type's layout (R1266), so `widen` reads the place as it is.
            y::Rhs::Proj(p)
            | y::Rhs::Move(p)
            | y::Rhs::Widen {
                copy: false,
                place: p,
            } => {
                let (at, s) = self.place(p)?;
                Ok(self.read(&at, &s))
            }
            // `copy` of a `View` or `StrView` is the owned value it shows (4.2); `yan-opt` has made
            // every copy that is itself a view, a `MutView`'s or a type parameter's, a read.
            y::Rhs::Copy(p) => {
                let (at, s) = self.place(p)?;
                let v = self.read(&at, &s);
                match &s {
                    Shape::View(e) => Ok(vec![self.view_copy(&v, e)?]),
                    Shape::StrView => Ok(vec![self.str_view_copy(&v)]),
                    _ => self.clone_value(v, &s),
                }
            }
            y::Rhs::Widen {
                copy: true,
                place: p,
            } => {
                let (at, s) = self.place(p)?;
                let v = self.read(&at, &s);
                self.clone_value(v, &s)
            }
            y::Rhs::Dyn { .. } => unsupported("`dyn` values on the native backends (#1244)"),
            y::Rhs::Ctor(c) => self.ctor(c, want, &mut Vec::new()),
            y::Rhs::Try(c) => {
                let v = self.var(want.clone());
                let ops = Self::ops(&v);
                self.call(c, Some(v))?;
                Ok(ops)
            }
            y::Rhs::Propagate { call, via, drops } => {
                self.propagate(call, via.as_deref(), drops, want)
            }
            y::Rhs::Closure(c) => self.make_closure(c, want),
        }
    }

    /// Whether each path `d` leaves out names a part of its local.
    pub(super) fn check_parts(&self, d: &y::Dropped) -> R<()> {
        let shape = self.names.get(&d.name).map(|v| &v.shape);
        match (d.except.iter()).find(|p| !shape.is_some_and(|s| s.resolves(&p.path))) {
            Some(p) => unsupported(format!(
                "a move out of `{}.{}`, which is not a field",
                d.name,
                p.path.join(".")
            )),
            None => Ok(()),
        }
    }

    /// Drops local `d`, which holds `variant` if that is known.
    pub(super) fn drop_name(&mut self, d: &y::Dropped, variant: Option<&y::Name>) {
        if self.pipes.remove(&d.name).is_some() {
            return;
        }
        if let Some(v) = self.names.get(&d.name).cloned() {
            let at = At::Reg(v.locals.clone());
            let after = self.at_end(&v.shape);
            match variant.filter(|k| self.splits(&v.shape, k)) {
                Some(k) => self.glue_variant(&v.shape, &at, &d.except, k),
                None => self.glue_except(&v.shape, &at, &d.except),
            }
            if let Some(no) = after {
                self.goto(no);
                self.cur = no;
            }
        }
    }

    /// `glue` of what is left of the `s` at `at` without the parts `moved`: every other field is
    /// dropped, and the block of a boxed value is freed. It reads no part that has moved.
    fn glue_except(&mut self, s: &Shape, at: &At, moved: &[y::Part]) {
        if moved.is_empty() || !self.has_heap(s) {
            let v = self.read(at, s);
            return self.glue(s, &v);
        }
        if !self.heap_left(s, moved) {
            return;
        }
        match s {
            Shape::Rec(..) | Shape::Tuple(_) => {
                for (f, start, fs) in s.fields().expect("an aggregate") {
                    self.glue_field(fs, &at.part(start, fs.width()), moved, &f);
                }
            }
            Shape::Sum(_, vs) => {
                let tag = self.read(&at.part(0, 1), &Shape::Scalar(I64)).remove(0);
                let Operand::Local(tag) = tag else {
                    unreachable!("a sum's tag is a local")
                };
                let join = self.block_new();
                let arms: Vec<BlockId> = vs.iter().map(|_| self.block_new()).collect();
                self.switch(tag, arms.clone());
                for (arm, (name, _)) in arms.into_iter().zip(vs) {
                    self.cur = arm;
                    self.glue_variant(s, at, moved, name);
                    self.finish(Term::Jump(join));
                }
                self.cur = join;
            }
            Shape::Boxed(k) => {
                let p = self.read(at, s).remove(0);
                self.glue_except(k.get(), &At::Words(p.clone(), 0), moved);
                self.free(RtFn::EnvFree, p);
            }
            Shape::Named(k) => self.glue_except(k.get(), at, moved),
            _ => {
                let v = self.read(at, s);
                self.glue(s, &v);
            }
        }
    }

    /// Drops the fields of variant `name`, which the `s` at `at` holds, without the parts `moved`
    /// of it.
    pub(super) fn glue_variant(&mut self, s: &Shape, at: &At, moved: &[y::Part], name: &str) {
        let (_, mut start, fs) = s.variant(name).expect("a variant of the sum");
        let inside = under(moved, name);
        for (f, fs) in fs {
            self.glue_field(fs, &at.part(start, fs.width()), &inside, f);
            start += fs.width();
        }
    }

    /// Whether what is left of `s` without the parts `moved` may own memory.
    fn heap_left(&self, s: &Shape, moved: &[y::Part]) -> bool {
        let field = |fs: &Shape, moved: &[y::Part], name: &str| {
            let inside = under(moved, name);
            match inside.iter().find(|p| p.path.is_empty()) {
                Some(p) if p.flag.is_none() => matches!(fs, Shape::Boxed(_)),
                Some(_) => self.has_heap(fs),
                None => self.heap_left(fs, &inside),
            }
        };
        match s {
            _ if moved.is_empty() => self.has_heap(s),
            Shape::Rec(..) | Shape::Tuple(_) => {
                let mut fields = s.fields().expect("an aggregate").into_iter();
                fields.any(|(f, _, fs)| field(fs, moved, &f))
            }
            Shape::Sum(_, vs) => vs.iter().any(|(name, fs)| {
                let inside = under(moved, name);
                fs.iter().any(|(f, fs)| field(fs, &inside, f))
            }),
            Shape::Named(k) => self.heap_left(k.get(), moved),
            _ => self.has_heap(s),
        }
    }

    fn glue_field(&mut self, fs: &Shape, at: &At, moved: &[y::Part], name: &str) {
        self.drop_part(fs, under(moved, name), at);
    }

    /// Drops what the field of shape `s` at `at` holds but for the parts `moved` below it.
    pub(super) fn drop_at(&mut self, at: &At, s: &Shape, moved: Vec<y::Part>) {
        if self.has_heap(s) {
            self.drop_part(s, moved, at);
        }
    }

    /// Drops the field of shape `fs` at `at`, but for the parts `moved` below it. It is read only
    /// where it is still there.
    fn drop_part(&mut self, fs: &Shape, moved: Vec<y::Part>, at: &At) {
        let (whole, inside): (Vec<y::Part>, Vec<y::Part>) =
            moved.into_iter().partition(|p| p.path.is_empty());
        let Some(field) = whole.into_iter().next() else {
            return self.glue_except(fs, at, &inside);
        };
        // The field moved whole, on the paths that cleared its flag if it has one.
        let flag = field.flag.map(|f| self.names[&f].locals[0]);
        let join = flag.map(|f| {
            let (there, moved) = self.branch(Operand::Local(f));
            let join = self.block_new();
            self.cur = there;
            self.glue_except(fs, at, &inside);
            if let At::Reg(ls) = at {
                let v: Vec<Operand> = ls.iter().map(|l| Operand::Local(*l)).collect();
                self.mark_slots(&v, fs);
            }
            self.goto(join);
            self.cur = moved;
            join
        });
        // Its value left its block, which a boxed field still owns.
        if matches!(fs, Shape::Boxed(_)) {
            let p = self.read(at, fs).remove(0);
            self.free(RtFn::EnvFree, p);
        }
        if let Some(join) = join {
            self.goto(join);
            self.cur = join;
        }
    }

    /// `c?`: its `Ok` value, or return its error from this function.
    pub(super) fn propagate(
        &mut self,
        c: &y::Call,
        via: Option<&[y::Name]>,
        drops: &[y::Dropped],
        want: &Shape,
    ) -> R<Vec<Operand>> {
        drops.iter().try_for_each(|d| self.check_parts(d))?;
        let mine = self.sig(self.me as FuncId).ret.clone();
        if self.callee(c)?.is_none() && self.replay_failure(&mine) && Self::is_cap_op(c) {
            // The operation's own replay check fails `ReplayDiverged` with these drops.
            let v = self.var(want.clone());
            let ops = Self::ops(&v);
            self.replay_drops = drops.to_vec();
            let done = self.call(c, Some(v));
            self.replay_drops.clear();
            done?;
            return Ok(ops);
        }
        let theirs = match self.callee(c)? {
            Some(func) => self.sig(func).ret.clone(),
            // `fs.read`, `fs.read_os`, `fs.list_dir` and `fs.read_dir` fail with the `FsError`
            // the caller propagates; their lowering checks that.
            None if matches!(
                registry::id(&c.path.join(".")),
                Some(
                    id::STD_FS_READ
                        | id::STD_FS_READ_OS
                        | id::STD_FS_LIST_DIR
                        | id::STD_FS_READ_DIR
                )
            ) =>
            {
                let Some((_, _, mine_e)) = mine.variant("Err") else {
                    return unsupported("`?` outside a failing function");
                };
                let ok = match registry::id(&c.path.join(".")) {
                    Some(id::STD_FS_LIST_DIR) => Shape::List(Box::new(Shape::Path)),
                    // std's `DirEntry`, its copy beside a module's own (#4188).
                    Some(id::STD_FS_READ_DIR) => {
                        Shape::List(Box::new(self.std_named("fs", "DirEntry")?))
                    }
                    _ => Shape::Str,
                };
                result(ok, mine_e[0].1.clone())
            }
            None => match self.names.get(&c.path.join(".")).map(|v| &v.shape) {
                // A closure value whose type has `fail` returns a `Result`.
                Some(Shape::Fn(_, ret)) => (**ret).clone(),
                _ => match self.intrinsic_result(c)? {
                    Some(s) => s,
                    None => return unsupported(format!("`?` on `{}`", c.path.join("."))),
                },
            },
        };
        let (Some((_, ok_at, okfs)), Some((_, err_at, efs)), Some((_, _, mine_e))) = (
            theirs.variant("Ok"),
            theirs.variant("Err"),
            mine.variant("Err"),
        ) else {
            return unsupported("`?` outside a failing function");
        };
        let (e, mine_e) = (efs[0].1.clone(), mine_e[0].1.clone());
        let got = okfs[0].1.clone();
        let r = self.var(theirs);
        let v = Self::ops(&r);
        self.call(c, Some(r))?;
        let is_ok = self.scalar_op(ScalarOp::Eq, I64, vec![v[0].clone(), Operand::Int(0)]);
        let (ok, err) = self.branch(is_ok);
        self.cur = err;
        let ev = v[err_at..err_at + e.width()].to_vec();
        let (ev, e) = match via {
            Some(f) => self.converted_error(f, ev, &e)?,
            None => (ev, e),
        };
        let mut ev = self.widen_err(ev, &e, &mine_e)?;
        if self.shields > 0 {
            ev = self.shield_failure(&mine_e, ev);
        }
        self.unwind(drops, Some((&mine_e, &ev)));
        self.ret(Self::variant_value(&mine, "Err", ev));
        self.cur = ok;
        // A statement `c?` asks for `Unit` and drops the value it discards.
        if *want == Shape::Scalar(Ty::Unit) && got != *want {
            self.glue(&got, &v[ok_at..ok_at + got.width()]);
        }
        Ok(v[ok_at..ok_at + want.width()].to_vec())
    }

    /// The `Result` a fallible std call `c`, or an operation of the program's own capability, makes,
    /// for `?` on it.
    fn intrinsic_result(&mut self, c: &y::Call) -> R<Option<Shape>> {
        if let Some(s) = self.user_result(c)? {
            return Ok(Some(s));
        }
        let cancelled = Shape::Rec(self.std_name("error", "Cancelled"), Vec::new());
        let cancelled = || cancelled.clone();
        Ok(match registry::id(&c.path.join(".")) {
            Some(id::STD_ACTOR_REPLY) => match Self::value_args(c)?.as_slice() {
                [(_, a)] => Some(self.atom_any(a)?.1),
                _ => None,
            },
            Some(id::STD_ENCODING_DECODE_UTF8) => Some(self.encoding_shape(Shape::Str)?),
            Some(id::STD_REGEX_COMPILE) => {
                let ok = self.std_named("regex", "Regex")?;
                let err = self.std_named("regex", "RegexError")?;
                Some(result(ok, err))
            }
            Some(id::STD_PROC_RUN) => {
                let ok = self.std_named("proc", "Output")?;
                let err = self.std_named("proc", "ProcError")?;
                Some(result(ok, err))
            }
            // std's `CliError`, `TimeError` and `ZonedDateTime`, their copies beside a module's
            // own types of their names (#4188).
            Some(id::STD_CLI_PARSE_ARGS) => match self.targ(c)? {
                Some(ok) => Some(result(ok, self.std_named("cli", "CliError")?)),
                None => None,
            },
            Some(i) if super::civil::fail_ok(i).is_some() => {
                let ok = match super::civil::fail_ok(i).expect("checked") {
                    "ZonedDateTime" => Some(self.std_named("time", "ZonedDateTime")?),
                    n => super::civil::std_type(n),
                };
                let err = self.std_named("time", "TimeError")?;
                ok.map(|o| result(o, err))
            }
            Some(id::STD_ERROR_CONTEXT) => self.context_shape(c)?,
            Some(i @ (id::STD_JSON_PARSE_VALUE | id::STD_JSON_PARSE_FLOAT)) => {
                Some(self.json_parse_result(i == id::STD_JSON_PARSE_FLOAT)?)
            }
            Some(id::STD_JSON_PARSE) => match self.targ(c)? {
                Some(ok) => Some(result(ok, self.std_named("json", "JsonError")?)),
                None => None,
            },
            Some(id::STD_PRELUDE_CHR) => Some(self.encoding_shape(Shape::Char)?),
            Some(id::STD_ENCODING_BASE64_DECODE) => Some(self.encoding_shape(Shape::Bytes)?),
            Some(id::STD_ENCODING_HEX_DECODE) => Some(self.encoding_shape(Shape::Bytes)?),
            Some(id::STD_CHAN_RECEIVER_RECV) => self
                .targ(c)?
                .map(|e| result(option(e), self.error_union(&["Cancelled", "Timeout"]))),
            Some(id::STD_PRELUDE_SELECT_WAIT) => Some(result(
                Shape::Scalar(I64),
                self.error_union(&["Cancelled", "Timeout"]),
            )),
            Some(id::STD_CHAN_RECEIVER_TRY_RECV) => match c.targs.as_slice() {
                [y::TArg::Type(t)] => Some(result(self.try_recv_shape(t)?, cancelled())),
                _ => None,
            },
            Some(id::STD_CHAN_SENDER_TRY_SEND) => match c.targs.as_slice() {
                [y::TArg::Type(t)] => {
                    let named = |n: &str, args| {
                        y::Type::Named(y::Named {
                            path: vec![n.into()],
                            args,
                        })
                    };
                    let fail = y::Type::Union(vec![
                        named(
                            &self.std_name("chan", "Full"),
                            vec![y::TArg::Type(t.clone())],
                        ),
                        named(&self.std_name("error", "Cancelled"), Vec::new()),
                    ]);
                    Some(result(Shape::Scalar(Ty::Unit), self.shape(&fail)?))
                }
                _ => None,
            },
            Some(id::STD_CHAN_SENDER_SEND) => Some(result(
                Shape::Scalar(Ty::Unit),
                self.error_union(&["Cancelled", "Timeout"]),
            )),
            Some(id::STD_SYNC_ATOMIC_WAIT) => Some(result(Shape::Scalar(Ty::Unit), cancelled())),
            Some(id::STD_TIME_SLEEP | id::STD_TIME_SLEEP_UNTIL) => Some(result(
                Shape::Scalar(Ty::Unit),
                self.error_union(&["Cancelled", "Timeout"]),
            )),
            Some(id::STD_ACTOR_RETAKE) => match c.targs.get(2) {
                Some(y::TArg::Type(f)) => Some(result(Shape::Scalar(Ty::Unit), self.shape(f)?)),
                _ => None,
            },
            _ => None,
        })
    }

    /// The failure `ev` of shape `e` as one of the fail type `f`: `e` itself, a member of the
    /// union `f`, or a union of its members.
    pub(super) fn widen_err(&mut self, ev: Vec<Operand>, e: &Shape, f: &Shape) -> R<Vec<Operand>> {
        if e == f {
            return Ok(ev);
        }
        if let (Shape::Sum(en, evs), Shape::Rec(fname, _)) = (e, f)
            && en == "Union"
        {
            return self.narrow_err(ev, evs, fname, f);
        }
        let Shape::Sum(fu, fvs) = f else {
            return unsupported("`?` across error types");
        };
        if fu != "Union" {
            return unsupported("`?` across error types");
        }
        // Each member of `e` with its tag in `e` (none when `e` is one member) and its slots.
        let members: Vec<(Option<i128>, String, Vec<Operand>)> = match e {
            Shape::Sum(n, vs) if n == "Union" => {
                let mut at = 1;
                let mut out = Vec::new();
                for (tag, (name, fs)) in vs.iter().enumerate() {
                    let w: usize = fs.iter().map(|(_, s)| s.width()).sum();
                    out.push((Some(tag as i128), name.clone(), ev[at..at + w].to_vec()));
                    at += w;
                }
                out
            }
            _ => match fvs
                .iter()
                .find(|(_, fs)| matches!(fs.as_slice(), [(_, m)] if m == e))
            {
                Some((name, _)) => vec![(None, name.clone(), ev.clone())],
                None => return unsupported("`?` across error types"),
            },
        };
        let out = self.var(f.clone());
        let join = self.block_new();
        for (tag, name, payload) in members {
            if f.variant(&name).is_none() {
                // W863: the failure is not in the declared fail type; it cannot propagate.
                let Some(t) = tag else {
                    return unsupported("`?` across error types");
                };
                let is = self.scalar_op(ScalarOp::Eq, I64, vec![ev[0].clone(), Operand::Int(t)]);
                let (this, next) = self.branch(is);
                self.cur = this;
                self.finish(Term::Panic("contract.undeclared_failure"));
                self.cur = next;
                continue;
            }
            let next = match tag {
                Some(t) => {
                    let is =
                        self.scalar_op(ScalarOp::Eq, I64, vec![ev[0].clone(), Operand::Int(t)]);
                    let (this, next) = self.branch(is);
                    self.cur = this;
                    Some(next)
                }
                None => None,
            };
            let v = Self::variant_value(f, &name, payload);
            self.copy_to(&out.locals, v);
            self.goto(join);
            if let Some(n) = next {
                self.cur = n;
            }
        }
        if !self.done[self.cur as usize] && self.cur != join {
            self.finish(Term::Panic("unreachable"));
        }
        self.cur = join;
        Ok(Self::ops(&out))
    }

    /// The failure `ev` of the union `evs` as the single failure type `f` named `fname`: its
    /// member of that name, and a panic for any other member (W863).
    fn narrow_err(
        &mut self,
        ev: Vec<Operand>,
        evs: &[(String, Vec<(String, Shape)>)],
        fname: &str,
        f: &Shape,
    ) -> R<Vec<Operand>> {
        let Some(tag) = evs.iter().position(|(n, _)| n == fname) else {
            return unsupported("`?` across error types");
        };
        let at = 1 + evs[..tag]
            .iter()
            .flat_map(|(_, fs)| fs)
            .map(|(_, s)| s.width())
            .sum::<usize>();
        let w = f.width();
        let is = self.scalar_op(
            ScalarOp::Eq,
            I64,
            vec![ev[0].clone(), Operand::Int(tag as i128)],
        );
        let (this, other) = self.branch(is);
        self.cur = other;
        self.finish(Term::Panic("contract.undeclared_failure"));
        self.cur = this;
        Ok(ev[at..at + w].to_vec())
    }

    /// Lift `c` to its own function; its value is that code and a block of the captures.
    pub(super) fn make_closure(&mut self, c: &'m y::Closure, want: &Shape) -> R<Vec<Operand>> {
        let mut caps = Vec::new();
        let mut tys = HashMap::new();
        let mut vals = Vec::new();
        let mut captured_owners = Vec::new();
        for (conv, n, _) in &c.captures {
            let v = self.name(n)?.clone();
            if *conv == y::Conv::Inout {
                captured_owners.push(Shape::Scalar(Ty::Unit));
                vals.push(self.cell_of(n, &v)?);
                caps.push(Capture {
                    name: n.clone(),
                    shape: v.shape,
                    handler: v.handler,
                    served: v.served,
                    by_ref: true,
                });
                if let Some(t) = self.tys.get(n) {
                    tys.insert(n.clone(), *t);
                }
                continue;
            }
            let slots = Self::ops(&v);
            if yan_check::own::env_owns(*conv) {
                captured_owners.push(v.shape.clone());
            } else {
                // A word the environment does not own is a `Unit`, so offsets stay those of
                // the captures.
                captured_owners.extend(std::iter::repeat_n(Shape::Scalar(Ty::Unit), slots.len()));
            }
            vals.extend(if *conv == y::Conv::Let {
                self.clone_value(slots, &v.shape)?
            } else {
                // A `sink` capture moves the value in: its slots are the closure's now.
                slots
            });
            caps.push(Capture {
                name: n.clone(),
                shape: v.shape,
                handler: v.handler,
                served: v.served,
                by_ref: false,
            });
            if let Some(t) = self.tys.get(n) {
                tys.insert(n.clone(), *t);
            }
        }
        for n in yan_core::facts::cap_args(&c.body) {
            if !self.caps.contains_key(&n) || caps.iter().any(|c| c.name == n) {
                continue;
            }
            if let Some(v) = self.names.get(&n) {
                vals.extend(Self::ops(v));
                caps.push(Capture {
                    name: n,
                    shape: v.shape.clone(),
                    handler: v.handler,
                    served: v.served,
                    by_ref: false,
                });
            }
        }
        let Shape::Fn(ps, ret) = want else {
            return unsupported("a closure of this type");
        };
        let mut params = vec![(y::Conv::Let, Shape::Scalar(Ty::Ptr))];
        params.extend(ps.iter().map(|s| (y::Conv::Let, s.clone())));
        let ok = match ret.variant("Err").filter(|_| c.fail.is_some()) {
            Some(_) => match &**ret {
                Shape::Sum(_, vs) => vs[0].1[0].1.clone(),
                _ => unreachable!("a Result"),
            },
            None => (**ret).clone(),
        };
        let id = {
            let mut m = self.mono.borrow_mut();
            let id = m.sigs.len() as FuncId;
            m.sigs.push(Sig {
                params,
                ok,
                ret: (**ret).clone(),
                fails: c.fail.is_some(),
            });
            m.todo.push(Todo::Closure(c, caps, tys, self.caps.clone()));
            id
        };
        if self.costing && !vals.is_empty() {
            self.count(1);
        }
        let block = self.closure_env(vals.len(), Shape::Tuple(captured_owners));
        self.write(&At::Words(block.clone(), 0), vals);
        Ok(vec![Operand::Func(id), block])
    }

    /// `c` of shape `want`, whose boxed fields take the blocks of `spare` that fit.
    pub(super) fn ctor(
        &mut self,
        c: &y::Ctor,
        want: &Shape,
        spare: &mut reuse::Spare,
    ) -> R<Vec<Operand>> {
        match (c, want) {
            (y::Ctor::Tuple(xs), Shape::Tuple(ss)) if xs.len() == ss.len() => {
                let mut v = Vec::new();
                for (x, s) in xs.iter().zip(ss) {
                    v.extend(self.atom(x, s)?);
                }
                Ok(v)
            }
            (y::Ctor::Named { path, fields, .. }, _) => {
                let name = path.last().expect("named");
                let (tag, start, fs): (Option<i128>, usize, Vec<(String, Shape)>) = match want {
                    Shape::Rec(_, fs) => (None, 0, fs.clone()),
                    Shape::Sum(..) => match want.variant(name) {
                        Some((t, at, fs)) => (Some(t), at, fs.to_vec()),
                        None => return unsupported(format!("constructor `{name}`")),
                    },
                    _ => return unsupported(format!("constructor `{name}`")),
                };
                let mut v: Vec<Operand> = want.tys().into_iter().map(zero).collect();
                if let Some(t) = tag {
                    v[0] = Operand::Int(t);
                }
                let mut at = start;
                for (n, s) in &fs {
                    let Some((_, x)) = fields.iter().find(|(f, _)| f == n) else {
                        return unsupported(format!("constructor `{name}` without field `{n}`"));
                    };
                    let xv = match s {
                        Shape::Boxed(k) => {
                            let v = self.atom(x, k.get())?;
                            vec![self.boxed_in(v, spare)]
                        }
                        s => self.atom(x, s)?,
                    };
                    let w = xv.len();
                    v.splice(at..at + w, xv);
                    at += w;
                }
                Ok(v)
            }
            _ => unsupported("a constructor"),
        }
    }
}

/// The parts of `moved` below the field or variant `name`, by their paths from there.
pub(super) fn under(moved: &[y::Part], name: &str) -> Vec<y::Part> {
    let below = moved.iter().filter_map(|p| {
        let (first, path) = p.path.split_first()?;
        (first == name).then(|| y::Part {
            path: path.to_vec(),
            flag: p.flag.clone(),
        })
    });
    below.collect()
}
