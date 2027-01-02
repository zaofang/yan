//! `View[T]` (4.5) in native code: the list block it borrows, the index of its first element and
//! its length, three slots. Reading an element checks it against the view's length and reads the
//! list's slot; making, slicing and passing a view copy no element. A `View[u8]` may borrow a
//! `bytes` block instead, so it has a fourth slot saying which (decision #3014).

use super::time::U64;
use super::*;

/// A byte, the element of a `View[u8]` and of `bytes`.
pub(super) const U8: Ty = Ty::Int(IntTy {
    bits: 8,
    signed: false,
});

impl<'a, 'm> Fn<'a, 'm> {
    /// The slots of element `i` of the view `v`; a `bounds` panic with the view's length when
    /// there is none.
    pub(super) fn view_elem(&mut self, v: &[Operand], i: Operand, e: &Shape) -> At {
        let k = self.view_index(v, i);
        self.run_at(&Self::view_src(v), k, e)
    }

    /// Element `i` of the view `v` as its list slot, for a write through it. Only a `MutView`
    /// is written through, and a `MutView[u8]` of a `bytes` block is E201, so the block is a
    /// list whatever a fourth slot says.
    pub(super) fn view_slot(&mut self, v: &[Operand], i: Operand, e: &Shape) -> At {
        let k = self.view_index(v, i);
        match v.get(3) {
            Some(kind) => At::Byte {
                block: v[0].clone(),
                kind: kind.clone(),
                k,
            },
            None => self.elem_at(v[0].clone(), k, e),
        }
    }

    /// Writes the byte `v` at `k` of a `bytes` block (`kind` 1) or a list block (0).
    pub(super) fn write_byte(
        &mut self,
        block: &Operand,
        kind: &Operand,
        k: &Operand,
        v: Vec<Operand>,
    ) {
        let bytes = self.scalar_op(ScalarOp::Eq, I64, vec![kind.clone(), Operand::Int(1)]);
        let (yes, no) = self.branch(bytes);
        let join = self.block_new();
        self.cur = yes;
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::BytesSet,
            args: vec![block.clone(), k.clone(), v[0].clone()],
        });
        self.goto(join);
        self.cur = no;
        let at = self.elem_at(block.clone(), k.clone(), &Shape::Scalar(U8));
        self.write(&at, v);
        self.goto(join);
        self.cur = join;
    }

    /// Element `i` of the view `v` counted from its block's start, after checking `i` against
    /// the view's length.
    fn view_index(&mut self, v: &[Operand], i: Operand) -> Operand {
        let (start, len) = (v[1].clone(), v[2].clone());
        // `0 <= i < len` as one unsigned comparison: a view's length is never negative, and a
        // negative `i` reads as a word above every length.
        let inside = self.scalar_op(ScalarOp::Lt, U64, vec![i.clone(), len.clone()]);
        let (index, length) = (self.lit("index"), self.lit("length"));
        self.check_fields(inside, "bounds", vec![(index, i.clone()), (length, len)]);
        // A view lies within its block, whose length is an `int`.
        self.scalar_op(ScalarOp::Add, I64, vec![start, i])
    }

    /// The list block `l` as a view of it holds it: retagged (6.6), where the program has a `Ptr`
    /// that could write past the borrow.
    fn borrowed(&mut self, l: &Operand, kind: RetagKind) -> Operand {
        if !self.mono.borrow().raw_ptrs {
            return l.clone();
        }
        let b = self.local(Ty::Ptr);
        self.emit(Inst::Copy {
            dst: b,
            src: l.clone(),
        });
        self.emit(Inst::Retag {
            ptr: b,
            bytes: None,
            kind,
            protected: false,
        });
        Operand::Local(b)
    }

    /// The block a view `v` borrows, then the fourth slot of a `View[u8]` when it has one: the
    /// `src` of [`Self::run_at`].
    pub(super) fn view_src(v: &[Operand]) -> Vec<Operand> {
        let mut src = vec![v[0].clone()];
        src.extend(v.get(3).cloned());
        src
    }

    /// Element `k` of the block `src[0]` that a view borrows, counted from the block's start, which lies within it.
    /// `src[1]`, a `View[u8]`'s fourth slot, is 1 for a `bytes` block and 0 for a list block; a
    /// `View[u8]`'s element is the byte's value, the others are read in place.
    pub(super) fn run_at(&mut self, src: &[Operand], k: Operand, e: &Shape) -> At {
        let Some(kind) = src.get(1) else {
            return self.elem_at(src[0].clone(), k, e);
        };
        let c = self.local(U8);
        let bytes = self.scalar_op(ScalarOp::Eq, I64, vec![kind.clone(), Operand::Int(1)]);
        let (yes, no) = self.branch(bytes);
        let join = self.block_new();
        self.cur = yes;
        let src0 = src[0].clone();
        let byte = self.rt(RtFn::BytesByte, U8, vec![src0, k.clone()]);
        self.emit(Inst::Copy { dst: c, src: byte });
        self.goto(join);
        self.cur = no;
        let At::Mem(p, _) = self.elem_at(src[0].clone(), k, e) else {
            unreachable!("a list element")
        };
        self.emit(Inst::Load {
            dst: c,
            ptr: p,
            at: Cell::new(0, 1),
        });
        self.goto(join);
        self.cur = join;
        At::Reg(vec![c])
    }

    /// `b[i]` of the `bytes` block `b`, a value: bounds-checked, negative `i` from the end.
    pub(super) fn byte_at(&mut self, b: Operand, i: Operand) -> At {
        let Operand::Local(c) = self.rt(RtFn::BytesIndex, U8, vec![b, i]) else {
            unreachable!("rt gives a local")
        };
        At::Reg(vec![c])
    }

    /// A new list block holding the view's element slots, shallow: its elements stay owned by
    /// the view's source, so it is freed with `ListFree` alone. A view of a `bytes` block gives
    /// the list of its bytes.
    pub(super) fn view_list(&mut self, v: &[Operand]) -> Operand {
        let end = self.scalar_op(ScalarOp::AddChecked, I64, vec![v[1].clone(), v[2].clone()]);
        let Some(kind) = v.get(3) else {
            return self.rt(
                RtFn::ListSliceExact,
                Ty::Ptr,
                vec![v[0].clone(), v[1].clone(), end],
            );
        };
        let l = self.local(Ty::Ptr);
        let bytes = self.scalar_op(ScalarOp::Eq, I64, vec![kind.clone(), Operand::Int(1)]);
        let (yes, no) = self.branch(bytes);
        let join = self.block_new();
        self.cur = yes;
        let b = self.rt(
            RtFn::BytesSlice,
            Ty::Ptr,
            vec![v[0].clone(), v[1].clone(), end.clone()],
        );
        let a = self.rt(RtFn::BytesToList, Ty::Ptr, vec![b.clone()]);
        self.free(RtFn::BytesFree, b);
        self.emit(Inst::Copy { dst: l, src: a });
        self.goto(join);
        self.cur = no;
        let a = self.rt(
            RtFn::ListSliceExact,
            Ty::Ptr,
            vec![v[0].clone(), v[1].clone(), end],
        );
        self.emit(Inst::Copy { dst: l, src: a });
        self.goto(join);
        self.cur = join;
        Operand::Local(l)
    }

    /// A new list of copies of the elements of the view `v`, of element shape `e`: `copy v`
    /// (4.2) and `std.list.of_view`.
    pub(super) fn view_copy(&mut self, v: &[Operand], e: &Shape) -> R<Operand> {
        let l = self.view_list(v);
        if self.has_heap(e) {
            let n = self.rt(RtFn::ListLen, I64, vec![l.clone()]);
            self.each(n, |me, i| {
                let at = me.elem_at(l.clone(), i, e);
                let ev = me.read(&at, e);
                let c = me.clone_value(ev, e)?;
                me.write(&at, c);
                Ok(())
            })?;
        }
        Ok(l)
    }

    /// The view of every element of the list block `l`.
    fn whole_list(&mut self, l: &Operand, e: &Shape, kind: RetagKind) -> Vec<Operand> {
        let n = self.rt(RtFn::ListLen, I64, vec![l.clone()]);
        let mut view = vec![self.borrowed(l, kind), Operand::Int(0), n];
        if e.byte_elems() {
            view.push(Operand::Int(0));
        }
        view
    }

    /// The view of every byte of the `bytes` block `b`.
    fn whole_bytes(&mut self, b: &Operand) -> Vec<Operand> {
        let n = self.rt(RtFn::BytesLen, I64, vec![b.clone()]);
        vec![b.clone(), Operand::Int(0), n, Operand::Int(1)]
    }

    /// The `MutView` of the list or `bytearray` at a field or an element: it is viewed where it
    /// lies.
    pub(super) fn mut_view_of(&mut self, p: &y::Place, dst: Option<&Var>) -> R<()> {
        let (at, s) = self.place(p)?;
        let block = self.read(&at, &s).remove(0);
        let view = match &s {
            Shape::List(e) => self.whole_list(&block, e, RetagKind::Unique),
            Shape::ByteArray => self.whole_bytes(&block),
            _ => return unsupported("a `MutView` of what is no list"),
        };
        if let Some(d) = dst {
            self.copy_to(&d.locals.clone(), view);
        }
        Ok(())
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
            id::STD_LIST_MUT_VIEW,
            id::STD_ENCODING_BYTEARRAY_MUT_VIEW,
            id::STD_LIST_OF_VIEW,
            id::STD_ENCODING_VIEW,
            id::STD_MUT_SLICES_LEN,
            id::STD_MUT_SLICES_SLICE_CLAMPED,
            id::STD_MUT_SLICES_VIEW,
            id::STD_SLICES_LEN,
            id::STD_SLICES_SLICE_CLAMPED,
            id::STD_SLICES_SLICE_EXACT,
            id::STD_SLICES_BISECT_LEFT,
            id::STD_SLICES_BISECT_RIGHT,
            id::STD_SLICES_ITER,
        ]
        .contains(&id)
        {
            return Ok(false);
        }
        let args = Self::value_args(c)?;
        let (v, s) = self.atom_any(args[0].1)?;
        let out = match (id, &s) {
            // A `MutView` of a list writes its elements where they are: the same three slots.
            (id::STD_LIST_VIEW, Shape::List(e)) => self.whole_list(&v[0], e, RetagKind::Frozen),
            (id::STD_LIST_MUT_VIEW, Shape::List(e)) => self.whole_list(&v[0], e, RetagKind::Unique),
            // A `bytes` where a `View[u8]` is expected: the block's bytes, in place.
            (id::STD_ENCODING_VIEW, Shape::Bytes)
            | (id::STD_ENCODING_BYTEARRAY_MUT_VIEW, Shape::ByteArray) => self.whole_bytes(&v[0]),
            (id::STD_LIST_OF_VIEW | id::STD_SLICES_ITER, Shape::View(e)) => {
                let l = self.view_copy(&v, e)?;
                // An `iter` is an owned list, its cursor in the `limit` slot (`std.list.iter`).
                if id == id::STD_SLICES_ITER {
                    self.emit(Inst::Rt {
                        dst: None,
                        f: RtFn::DqLimit,
                        args: vec![l.clone(), Operand::Int(0)],
                    });
                }
                vec![l]
            }
            (id::STD_SLICES_LEN | id::STD_MUT_SLICES_LEN, Shape::View(_)) => vec![v[2].clone()],
            (id::STD_MUT_SLICES_VIEW, Shape::View(_)) => v.clone(),
            (id::STD_SLICES_SLICE_CLAMPED | id::STD_MUT_SLICES_SLICE_CLAMPED, Shape::View(_)) => {
                let opt = option(Shape::Scalar(I64));
                let lo = self.atom(args[1].1, &opt)?;
                let hi = self.atom(args[2].1, &opt)?;
                let len = v[2].clone();
                let lo = self.slice_bound(&opt, &lo, Operand::Int(0), &len);
                let hi = self.slice_bound(&opt, &hi, len.clone(), &len);
                // Both ends are in `0..=len` and `start + len` fits, so neither overflows.
                let n = self.scalar_op(ScalarOp::Sub, I64, vec![hi, lo.clone()]);
                let empty = self.scalar_op(ScalarOp::Lt, I64, vec![n.clone(), Operand::Int(0)]);
                let n = self.pick(empty, Operand::Int(0), n);
                let start = self.scalar_op(ScalarOp::Add, I64, vec![v[1].clone(), lo]);
                let mut out = vec![v[0].clone(), start, n];
                out.extend(v.get(3).cloned());
                out
            }
            // R499 over a view: `0 <= start <= stop <= len`, or a `bounds` panic.
            (id::STD_SLICES_SLICE_EXACT, Shape::View(_)) => {
                let i = self.atom(args[1].1, &Shape::Scalar(I64))?[0].clone();
                let j = self.atom(args[2].1, &Shape::Scalar(I64))?[0].clone();
                let len = v[2].clone();
                let fields = |me: &mut Self| {
                    let (s, t, n) = (me.lit("start"), me.lit("stop"), me.lit("length"));
                    vec![(s, i.clone()), (t, j.clone()), (n, len.clone())]
                };
                for (op, a, b) in [
                    (ScalarOp::Ge, i.clone(), Operand::Int(0)),
                    (ScalarOp::Le, i.clone(), j.clone()),
                    (ScalarOp::Le, j.clone(), len.clone()),
                ] {
                    let ok = self.scalar_op(op, I64, vec![a, b]);
                    let f = fields(self);
                    self.check_fields(ok, "bounds", f);
                }
                let n = self.scalar_op(ScalarOp::SubChecked, I64, vec![j.clone(), i.clone()]);
                let start = self.scalar_op(ScalarOp::AddChecked, I64, vec![v[1].clone(), i]);
                let mut out = vec![v[0].clone(), start, n];
                out.extend(v.get(3).cloned());
                out
            }
            // A position counts from the view's start (R494).
            (id::STD_SLICES_BISECT_LEFT | id::STD_SLICES_BISECT_RIGHT, Shape::View(e)) => {
                let right = id == id::STD_SLICES_BISECT_RIGHT;
                let name = c.path.join(".");
                let key = args[2].1;
                let keyed = !matches!(key, y::Atom::Name(n, _) if n == "None");
                let kf = if keyed { Some(self.key_fn(key)?) } else { None };
                let x = self.atom(args[1].1, kf.as_ref().map_or(&**e, |k| &k.1))?;
                let end =
                    self.scalar_op(ScalarOp::AddChecked, I64, vec![v[1].clone(), v[2].clone()]);
                let range = (v[1].clone(), end);
                let src = Self::view_src(&v);
                let at = self.bisect_in(&name, &src, range, e, x, right, kf.as_ref())?;
                vec![self.scalar_op(ScalarOp::SubChecked, I64, vec![at, v[1].clone()])]
            }
            _ => return unsupported(format!("call of `{}`", c.path.join("."))),
        };
        if let Some(d) = dst {
            self.copy_to(&d.locals.clone(), out);
        }
        Ok(true)
    }

    /// A slice bound `b` (an `int | None` of shape `opt`) clamped to `0..=len` as a list slice
    /// clamps it (R286): `None` is `default`, a negative bound counts from the end. Only the
    /// side the bound's sign picks is computed, with no overflow check: `x + len` runs only for
    /// `x < 0 <= len` (#3178 item 4).
    pub(super) fn slice_bound(
        &mut self,
        opt: &Shape,
        b: &[Operand],
        default: Operand,
        len: &Operand,
    ) -> Operand {
        let (tag, at, _) = opt.variant("Some").expect("an option");
        let x = b[at].clone();
        let r = self.local(I64);
        let neg = self.scalar_op(ScalarOp::Lt, I64, vec![x.clone(), Operand::Int(0)]);
        let (back, ahead) = self.branch(neg);
        let join = self.block_new();
        self.cur = back;
        let from_end = self.scalar_op(ScalarOp::Add, I64, vec![x.clone(), len.clone()]);
        let below = self.scalar_op(ScalarOp::Lt, I64, vec![from_end.clone(), Operand::Int(0)]);
        let v = self.pick(below, Operand::Int(0), from_end);
        self.emit(Inst::Copy { dst: r, src: v });
        self.goto(join);
        self.cur = ahead;
        let over = self.scalar_op(ScalarOp::Gt, I64, vec![x.clone(), len.clone()]);
        let v = self.pick(over, len.clone(), x);
        self.emit(Inst::Copy { dst: r, src: v });
        self.goto(join);
        let some = self.scalar_op(ScalarOp::Eq, I64, vec![b[0].clone(), Operand::Int(tag)]);
        self.pick(some, Operand::Local(r), default)
    }
}

#[cfg(test)]
mod tests {
    /// `bytes` and `View[u8]` element reads take the byte's value from `rt.bytes_index` and
    /// `rt.bytes_byte`, with no load through a returned word (#3178 item 5).
    #[test]
    fn a_byte_index_is_a_value() {
        let src = "module t\npub record EncodingError { pub at: i64, pub reason: EncodingReason }\npub record OsStr { pub bytes: Bytes }\npub sum EncodingReason { Utf8, Hex, Base64, Scalar }\npub fn main(cap io: Io) -> Unit {\n    var _t1: Str = \"abc\"\n    let b: Bytes = std.text.bytes(let _t1)\n    let v: View[u8] = std.encoding.view(let b)\n    let _t2: u8 = b[1]\n    let _t3: u8 = v[0]\n    let _t4: Str = std.fmt.show[u8](let _t2)\n    let _t5: Str = std.fmt.show[u8](let _t3)\n    std.io.print(cap io, let _t4)\n    std.io.print(cap io, let _t5)\n    ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let text = crate::lower(&m.unwrap()).expect("lowers").to_string();
        let words: Vec<&str> = text
            .lines()
            .filter(|l| l.contains("rt.bytes_index(") || l.contains("rt.bytes_byte("))
            .filter_map(|l| l.split_whitespace().next())
            .collect();
        assert_eq!(words.len(), 2, "{text}");
        for w in words {
            assert!(
                !text.contains(&format!("load {w}[")),
                "{w} is loaded through\n{text}"
            );
        }
    }

    /// A write through a `MutView[u8]` element stores into the list slot: the element's place
    /// for a write is not the copy of its value that a read takes.
    #[test]
    fn a_byte_view_write_lands_in_the_list() {
        let src = "module t\npub record EncodingError { pub at: i64, pub reason: EncodingReason }\npub record OsStr { pub bytes: Bytes }\npub sum EncodingReason { Utf8, Hex, Base64, Scalar }\nfn fill(let m: MutView[u8], let x: u8) -> Unit {\n    m[0] = x\n    ret ()\n}\npub fn main(cap io: Io) -> Unit {\n    var xs: List[u8] = std.list.new[u8]()\n    std.list.append[u8](inout xs, sink 1)\n    let m: MutView[u8] = std.list.mut_view[u8](inout xs)\n    fill(let m, let 7)\n    let s: Str = std.fmt.show[List[u8]](let xs)\n    std.io.print(cap io, let s)\n    ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let text = crate::lower(&m.unwrap()).expect("lowers").to_string();
        let fill = text
            .split("\nfn ")
            .find(|f| f.contains("\"fill\""))
            .expect("fill is lowered");
        let slot = fill
            .lines()
            .find(|l| l.contains("rt.list_at("))
            .and_then(|l| l.split_whitespace().next())
            .expect("the element is a list slot");
        assert!(fill.contains(&format!("store {slot}[+0:1], ")), "{fill}");
    }

    /// A view slice clamps its bounds with no overflow check: every sum it forms is in range
    /// (#3178 item 4).
    #[test]
    fn a_view_slice_checks_no_overflow() {
        let src = "module t\nfn cut(let xs: View[i64], let a: i64, let b: i64) -> View[i64] from xs {\n    let _t1: Option[i64] = Some { value: a }\n    let _t2: Option[i64] = Some { value: b }\n    let _t3: View[i64] = std.slices.slice_clamped[i64](let xs, let _t1, let _t2)\n    ret _t3\n}\npub fn main() -> Unit {\n    var _t1: List[i64] = std.list.new[i64]()\n    let _t2: View[i64] = std.list.view[i64](let _t1)\n    let _t3: View[i64] = cut(let _t2, let 0, let 2)\n    ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let text = crate::lower(&m.unwrap()).expect("lowers").to_string();
        let cut = text.split("\"cut\"").nth(1).expect(&text);
        let cut = cut.split("\nfn ").next().unwrap_or(cut);
        assert!(cut.contains("i64.add "), "{cut}");
        assert!(!cut.contains("_checked"), "{cut}");
    }
}
