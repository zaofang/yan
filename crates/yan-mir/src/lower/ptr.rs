//! `core.ptr` (6.6): a `Ptr` is one word, its address. Its provenance is the checked machine's
//! alone: `Inst::Ptr` says how each pointer derives from another, and the machine keeps the
//! allocation and the borrow tag beside the address, in memory too. Native code copies addresses.
//! `read`, `write` and `offset` act on the byte layout of the pointee (`crate::layout`), as a
//! list's elements do. A local whose place `Ptr.of` takes lives in a stack slot for the whole
//! function (`Func::pinned`).

use super::*;

pub(super) const PTR_IDS: &[registry::Id] = &[
    id::STD_PTR_ADDR,
    id::STD_PTR_WITH_ADDR,
    id::STD_PTR_MAP_ADDR,
    id::STD_PTR_WITHOUT_PROVENANCE,
    id::STD_PTR_DANGLING,
    id::STD_PTR_EXPOSE_PROVENANCE,
    id::STD_PTR_WITH_EXPOSED_PROVENANCE,
    id::STD_PTR_OF,
    id::STD_PTR_AS_PTR,
    id::STD_PTR_OFFSET,
    id::STD_PTR_CAST,
    id::STD_PTR_READ,
    id::STD_PTR_TAKE,
    id::STD_PTR_WRITE,
    id::STD_PTR_RAW,
    id::STD_PTR_INTO_RAW,
    id::STD_PTR_HEAP_ALLOC,
    id::STD_PTR_HEAP_REMAP,
    id::STD_PTR_HEAP_ROOM,
    id::STD_PTR_HEAP_COPY,
    id::STD_PTR_HEAP_FREE,
    id::STD_PTR_SECTION_WORD,
];

impl<'m> Fn<'_, 'm> {
    /// The word of the `Ptr` `a`.
    fn pointer(&mut self, a: &y::Atom) -> R<Operand> {
        Ok(self.atom_any(a)?.0.swap_remove(0))
    }

    /// How an `e` behind a pointer lies in memory: as its type's `@layout` says, or no pointer
    /// reaches it.
    pub(super) fn in_memory(&self, e: &Shape) -> R<crate::layout::Mem> {
        let m = self.types.layouts.target(e);
        if !m.exact {
            return unsupported(
                "a pointer to a type that holds an `Atomic`, a `RawCell` or an `Uninit`, or an \
                 `@layout` not laid out yet",
            );
        }
        if m.align > 8 {
            return unsupported("a pointer to a type aligned to more than 8 bytes");
        }
        Ok(m)
    }

    /// The word that `op` makes of the pointer or address `p`.
    pub(super) fn ptr_op(&mut self, op: PtrOp, p: Operand, from: Option<Operand>) -> Operand {
        let dst = self.local(I64);
        self.emit(Inst::Ptr {
            dst,
            op,
            ptr: p,
            from,
        });
        Operand::Local(dst)
    }

    /// The `Option[Ptr[u8]]` that heap function `f` gives, into `dst`: its 0 is `None`.
    fn heap_block(&mut self, f: RtFn, args: Vec<Operand>, dst: Option<&Var>) {
        let p = self.rt(f, Ty::Ptr, args);
        let p = self.ptr_op(PtrOp::Root, p, None);
        if let Some(d) = dst {
            let v = self.c_value(Some(crate::ffi::Scalar::NullablePtr), p, &d.shape);
            self.copy_to(&d.locals.clone(), v);
        }
    }

    /// The address `n` elements of `stride` bytes past `p`, with the provenance of `p`.
    pub(super) fn element_address(&mut self, p: Operand, n: Operand, stride: i128) -> Operand {
        if n == Operand::Int(0) {
            return p;
        }
        let by = self.scalar_op(ScalarOp::MulChecked, I64, vec![n, Operand::Int(stride)]);
        let a = self.scalar_op(ScalarOp::AddChecked, I64, vec![p.clone(), by]);
        self.ptr_op(PtrOp::With, a, Some(p))
    }

    pub(super) fn ptr_call(&mut self, id: registry::Id, c: &y::Call, dst: Option<Var>) -> R<()> {
        let args = Self::value_args(c)?;
        let set = |me: &mut Self, v: Vec<Operand>| {
            if let Some(d) = &dst {
                me.copy_to(&d.locals.clone(), v);
            }
        };
        let elem = |me: &Self| -> R<Shape> {
            match me.targ(c)? {
                Some(e) => Ok(e),
                None => unsupported("a `Ptr` without its type"),
            }
        };
        // An atomic's value is no value of its bytes: a program loads and stores it.
        let whole = |me: &Self| -> R<Shape> {
            match elem(me)? {
                Shape::Atomic(_) => unsupported("a `Ptr` read or write of a whole `Atomic`"),
                Shape::Cell(_) | Shape::Uninit(_) => {
                    unsupported("a `Ptr` read or write of a whole `RawCell` or `Uninit`")
                }
                e => Ok(e),
            }
        };
        // `write` of a heap value would leak the slot's old blocks, which `Ptr` cannot know.
        let heap_free = |me: &Self| -> R<Shape> {
            match whole(me)? {
                e if !self.has_heap(&e) => Ok(e),
                e => unsupported(format!("a `Ptr` write of a value with heap blocks ({e:?})")),
            }
        };
        match (id, args.as_slice()) {
            (id::STD_PTR_OF, [(_, y::Atom::Name(n, _))]) => {
                let v = self.name(n)?;
                let (locals, shape) = (v.locals.clone(), v.shape.clone());
                if let Shape::Atomic(_) | Shape::Cell(_) | Shape::Uninit(_) = shape {
                    let a = self.ptr_op(PtrOp::Root, Operand::Local(locals[0]), None);
                    set(self, vec![a]);
                    return Ok(());
                }
                let m = self.in_memory(&shape)?;
                if !m.cells.iter().all(crate::layout::Spot::is_plain) {
                    let a = self.address_shared(&locals, m);
                    set(self, vec![a]);
                    return Ok(());
                }
                let cells = locals.into_iter().zip(m.cells.iter().map(|s| s.cell));
                let slots: Vec<_> = cells.filter(|(_, at)| at.size > 0).collect();
                let Some((first, _)) = slots.first().copied() else {
                    return unsupported("`Ptr.of` of a value of no bytes");
                };
                if !(self.pinned.iter()).any(|p| p.slots.iter().any(|(l, _)| *l == first)) {
                    let size = m.elem.size;
                    self.pinned.push(Pin {
                        size,
                        key: false,
                        slots,
                    });
                }
                let a = self.local(I64);
                self.emit(Inst::AddrOf {
                    dst: a,
                    local: first,
                });
                set(self, vec![Operand::Local(a)]);
            }
            (id::STD_PTR_AS_PTR, [(_, l)]) => {
                let list = self.scalar1(l)?;
                let e = elem(self)?;
                if let Shape::Atomic(_) | Shape::Cell(_) | Shape::Uninit(_) = e {
                    return unsupported(
                        "a pointer to the elements of a list of `Atomic`s or cells",
                    );
                }
                self.in_memory(&e)?;
                if let y::Atom::Name(n, _) = l {
                    self.freeze_list(n, list.clone());
                }
                let a = self.rt(RtFn::ListData, I64, vec![list]);
                let a = self.ptr_op(PtrOp::Root, a, None);
                set(self, vec![a]);
            }
            (id::STD_PTR_OFFSET, [(_, p), (_, n)]) => {
                let stride = self.in_memory(&elem(self)?)?.elem.size.into();
                let p = self.pointer(p)?;
                let n = self.scalar1(n)?;
                let a = self.element_address(p, n, stride);
                set(self, vec![a]);
            }
            // An `Owned` is its pointer; its drop is what `into_raw`'s caller gives up.
            (id::STD_PTR_CAST | id::STD_PTR_RAW | id::STD_PTR_INTO_RAW, [(_, p)]) => {
                let p = self.pointer(p)?;
                set(self, vec![p]);
            }
            (id::STD_PTR_READ | id::STD_PTR_TAKE, [(_, p)]) => {
                if matches!(c.targs.as_slice(), [y::TArg::Type(t)] if self.types.is_capability(t)) {
                    self.end(Term::Panic("forged"));
                }
                let e = whole(self)?;
                let p = self.pointer(p)?;
                let v = self.read(&At::Mem(p.clone(), self.in_memory(&e)?.cells), &e);
                if id == id::STD_PTR_TAKE {
                    self.mark_moved_at(&p, &e);
                }
                set(self, v);
            }
            (id::STD_PTR_WRITE, [(_, p), (_, v)]) => {
                let e = heap_free(self)?;
                let m = self.in_memory(&e)?;
                let p = self.pointer(p)?;
                let v = self.atom(v, &e)?;
                self.write(&At::Mem(p, m.cells), v);
            }
            (id::STD_PTR_ADDR | id::STD_PTR_EXPOSE_PROVENANCE, [(_, p)]) => {
                let op = match id {
                    id::STD_PTR_ADDR => PtrOp::Addr,
                    _ => PtrOp::Expose,
                };
                let p = self.pointer(p)?;
                let a = self.ptr_op(op, p, None);
                set(self, vec![a]);
            }
            (id::STD_PTR_WITH_ADDR, [(_, p), (_, a)]) => {
                let (p, a) = (self.pointer(p)?, self.scalar1(a)?);
                let a = self.ptr_op(PtrOp::With, a, Some(p));
                set(self, vec![a]);
            }
            (id::STD_PTR_MAP_ADDR, [(_, p), (_, f)]) => {
                let p = self.pointer(p)?;
                let (f, _) = self.atom_any(f)?;
                let a = self.ptr_op(PtrOp::Addr, p.clone(), None);
                let r = self.var(Shape::Scalar(I64));
                self.emit(Inst::CallIndirect {
                    dst: r.locals.clone(),
                    code: f[0].clone(),
                    args: vec![f[1].clone(), a],
                    params: vec![Ty::Ptr, I64],
                    ret: vec![I64],
                });
                let a = self.ptr_op(PtrOp::With, Operand::Local(r.locals[0]), Some(p));
                set(self, vec![a]);
            }
            (id::STD_PTR_WITHOUT_PROVENANCE | id::STD_PTR_WITH_EXPOSED_PROVENANCE, [(_, a)]) => {
                let op = match id {
                    id::STD_PTR_WITHOUT_PROVENANCE => PtrOp::Bare,
                    _ => PtrOp::Exposed,
                };
                let a = self.scalar1(a)?;
                let a = self.ptr_op(op, a, None);
                set(self, vec![a]);
            }
            (id::STD_PTR_DANGLING, []) => {
                let a = self.ptr_op(PtrOp::Bare, Operand::Int(1), None);
                set(self, vec![a]);
            }
            // One more block like a `Lazy` item's, which is the process's too.
            (id::STD_PTR_SECTION_WORD, []) => {
                let index = Operand::Int(self.mono.borrow().lazies.len() as i128);
                let p = self.rt(RtFn::LazySlot, Ty::Ptr, vec![index, Operand::Int(1)]);
                let p = self.ptr_op(PtrOp::Root, p, None);
                set(self, vec![p]);
            }
            (id::STD_PTR_HEAP_ALLOC, [(_, size), (_, align)]) => {
                let args = vec![self.scalar1(size)?, self.scalar1(align)?];
                self.heap_block(RtFn::HeapAlloc, args, dst.as_ref());
            }
            (id::STD_PTR_HEAP_REMAP, [(_, p), (_, size), (_, align), (_, new)]) => {
                let mut args = vec![self.pointer(p)?];
                for a in [size, align, new] {
                    args.push(self.scalar1(a)?);
                }
                self.heap_block(RtFn::HeapRemap, args, dst.as_ref());
            }
            (id::STD_PTR_HEAP_ROOM, [(_, y::Atom::Name(l, _)), (_, n)]) => {
                let list = Self::ops(&self.name(l)?.clone())[0].clone();
                let n = self.scalar1(n)?;
                let ok = self.rt(RtFn::ListReserve, Ty::Bool, vec![list, n]);
                set(self, vec![ok]);
            }
            (id::STD_PTR_HEAP_COPY, [(_, from), (_, to), (_, n)]) => {
                let args = vec![self.pointer(from)?, self.pointer(to)?, self.scalar1(n)?];
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HeapCopy,
                    args,
                });
            }
            (id::STD_PTR_HEAP_FREE, [(_, p), (_, size), (_, align)]) => {
                let args = vec![self.pointer(p)?, self.scalar1(size)?, self.scalar1(align)?];
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HeapFree,
                    args,
                });
            }
            _ => {
                return unsupported(format!(
                    "call of `{}` with these arguments",
                    c.path.join(".")
                ));
            }
        }
        Ok(())
    }
}

/// Whether some function of `defs` takes a `Ptr` to a list's elements (`as_ptr`).
pub(super) fn takes_list_ptr(defs: &[&y::FnDef]) -> bool {
    defs.iter()
        .filter_map(|f| f.body.as_ref())
        .any(|b| yan_core::facts::calls(b, "std.ptr.as_ptr"))
}

/// Whether some function of `defs` takes the address of a local (`Ptr.of`).
pub(super) fn takes_ptr(defs: &[&y::FnDef]) -> bool {
    defs.iter()
        .filter_map(|f| f.body.as_ref())
        .any(|b| yan_core::facts::calls(b, "std.ptr.of"))
}
