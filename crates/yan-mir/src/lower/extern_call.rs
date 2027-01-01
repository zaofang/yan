//! Calls of extern functions (12.1, 12.2) in native code: one yan-rt call that resolves the
//! symbol of the block's library, shared with the interpreter. A view crosses as the address of
//! its first element (12.5); its elements lie in memory as C lays them out.

use super::by_value::Raw;
use super::*;
use crate::ffi::{Fails, Scalar};
use yan_core::facts::UNNAMED;
use yan_rt::ffi::record::{FLOATS_AT, RESULT_AT, STACK_AT};
use yan_rt::ffi::views::{Elem, Slot};

const LONG: IntTy = IntTy {
    bits: 64,
    signed: true,
};
const ADDED: &str = "`yan-opt` adds it to a C enum";

impl Fn<'_, '_> {
    /// Lowers `c` when it names an extern function; false when it does not.
    pub(super) fn extern_call(&mut self, c: &y::Call, dst: Option<Var>) -> R<bool> {
        let name = c.path.join(".");
        let Some(ext) = self.types.externs.get(&name) else {
            return Ok(false);
        };
        let ext = ext.clone().map_err(|m| format!("{m} in native code"))?;
        self.require_caps(c, ext.capability.clone())?;
        let args = Self::value_args(c)?;
        let further = args.get(ext.args()..).unwrap_or_default();
        let ext = ext.further(&self.further(further, &name)?)?;
        if args.len() != ext.args() {
            return unsupported(format!("call of `{name}` with these arguments"));
        }
        let mut args = args.into_iter().map(|(_, a)| a);
        // The integer registers, the floating ones, and past `STACK_AT` the stack.
        let by_value = ext.by_value.as_ref();
        let mut words = vec![Operand::Int(0); STACK_AT + by_value.map_or(0, |b| b.places.stack)];
        let mut layouts = by_value.iter().flat_map(|b| &b.params);
        let mut records = Vec::new();
        let mut callbacks = ext.callbacks.iter();
        let mut lent = Vec::new();
        // The length of each view, by its integer slot.
        let mut lens = HashMap::new();
        for (p, at) in ext.params.iter().zip(ext.words()) {
            words[at] = match p {
                Scalar::Callback { escaping } => {
                    let sig = callbacks.next().expect("one for each callback");
                    let v = self.callback_arg(next_arg(&mut args)?, sig, *escaping)?;
                    if !escaping {
                        lent.push(v[1].clone());
                    }
                    for (d, v) in words[at..].iter_mut().zip(v) {
                        *d = v;
                    }
                    continue;
                }
                Scalar::Record => {
                    let e = layouts.next().expect("one for each record");
                    records.push(self.record_arg(next_arg(&mut args)?, e, &name)?);
                    continue;
                }
                // Filled below, from its views' lengths (12.5).
                Scalar::Count(_) => Operand::Int(0),
                Scalar::Ptr => self.atom_any(next_arg(&mut args)?)?.0.swap_remove(0),
                Scalar::NullablePtr => self.nullable_arg(next_arg(&mut args)?)?,
                Scalar::Enum(_) => {
                    let (v, s) = self.atom_any(next_arg(&mut args)?)?;
                    self.enum_int(v, &s)
                }
                Scalar::Bool => {
                    let b = self.scalar1(next_arg(&mut args)?)?;
                    self.pick(b, Operand::Int(1), Operand::Int(0))
                }
                Scalar::View(_) => {
                    let (first, len) = self.view_arg(next_arg(&mut args)?, &ext, at, &name)?;
                    lens.insert(at, len);
                    first
                }
                _ => self.scalar1(next_arg(&mut args)?)?,
            };
        }
        self.fill_counts(&ext, &lens, &mut words);
        self.freeable(&ext)?;
        let (r, raw) = match by_value {
            Some(by) => {
                let head = self.target(&ext);
                self.call_by_value(&ext, by, head, words, records)
            }
            None => {
                let (rt, ty) = match ext.ret {
                    Some(Scalar::F64) => (RtFn::FfiCallF64, Ty::F64),
                    Some(c) if let Some(t) = c.int() => (RtFn::FfiCall, Ty::Int(t)),
                    _ => (RtFn::FfiCall, I64),
                };
                let args = self.crossing(&ext, words);
                let r = self.local(ty);
                self.emit(Inst::Rt {
                    dst: Some(r),
                    f: rt,
                    args,
                });
                (r, Raw::Reg(Operand::Local(r)))
            }
        };
        for context in lent {
            self.free(RtFn::EnvFree, context);
        }
        if let Some(check) = ext.check {
            let Some(dst) = dst else {
                return unsupported(format!("a call of `{name}` whose failure is dropped"));
            };
            self.checked_result(&dst, &ext, check.fails, r, raw)?;
            return Ok(true);
        }
        let Some(Var { locals, shape, .. }) = dst else {
            return Ok(true);
        };
        let value = self.c_result(ext.ret, raw, &shape);
        for (d, v) in locals.iter().zip(value) {
            self.emit(Inst::Copy { dst: *d, src: v });
        }
        Ok(true)
    }

    /// The arguments of the yan-rt call that calls `ext` with the registers in `words`.
    fn crossing(&mut self, ext: &crate::ffi::ExternFn, mut words: Vec<Operand>) -> Vec<Operand> {
        words.truncate(RESULT_AT);
        for f in &mut words[FLOATS_AT..] {
            if *f == Operand::Int(0) {
                *f = Operand::F64(0.0);
            }
        }
        let mut args = self.target(ext);
        args.append(&mut words);
        args
    }

    /// The library, the symbol and the kind word of a call of `ext`.
    fn target(&mut self, ext: &crate::ffi::ExternFn) -> Vec<Operand> {
        let link = self.lit(&ext.link);
        let sym = self.lit(&ext.symbol);
        let kind = yan_rt::ffi::kind_word(ext.kind(), ext.cstr_mask(), ext.check_bits())
            | yan_rt::ffi::code_bits(ext.code_mask());
        vec![link, sym, Operand::Int(kind.into())]
    }

    /// The function that frees the `Owned` result of `ext`, if it has one, can be called.
    fn freeable(&self, ext: &crate::ffi::ExternFn) -> R<()> {
        let Some(free) = &ext.free else { return Ok(()) };
        match self.types.externs.get(free) {
            Some(Ok(f)) if f.params == [Scalar::Ptr] => Ok(()),
            Some(Err(m)) => Err(format!("{m} in native code")),
            _ => unsupported(format!("`{free}` as the free function of an `Owned`")),
        }
    }

    /// The drop of the `Owned` pointer `p`: one call of `free`, which its type names. C made the
    /// pointer, so the call needs no capability (5.4).
    pub(super) fn free_owned(&mut self, free: &str, p: Operand) {
        let ext = self.types.externs[free].clone();
        let ext = ext.expect("checked where the `Owned` was made");
        let mut words = vec![Operand::Int(0); RESULT_AT];
        words[0] = p;
        let args = self.crossing(&ext, words);
        self.rt(RtFn::FfiCall, I64, args);
    }

    /// The slots of `r`, which C passed or returned as `c`, as a value of shape `s`.
    pub(super) fn c_value(&mut self, c: Option<Scalar>, r: Operand, s: &Shape) -> Vec<Operand> {
        match c {
            None => Vec::new(),
            Some(Scalar::Bool) => {
                let ty = match r {
                    Operand::Local(l) => self.locals[l as usize],
                    _ => I64,
                };
                vec![self.scalar_op(ScalarOp::Ne, ty, vec![r, Operand::Int(0)])]
            }
            Some(Scalar::NullablePtr) => {
                let tag = |n| Operand::Int(s.variant(n).expect("an `Option`").0);
                let null = self.scalar_op(ScalarOp::Eq, I64, vec![r.clone(), Operand::Int(0)]);
                let tag = self.pick(null, tag("None"), tag("Some"));
                let mut v = Self::variant_value(s, "Some", vec![r]);
                v[0] = tag;
                v
            }
            Some(Scalar::Enum(t)) => {
                let ty = match r {
                    Operand::Local(l) => self.locals[l as usize],
                    _ => I64,
                };
                self.enum_value(r, ty, t, s)
            }
            Some(_) => vec![r],
        }
    }

    /// The integer that the C enum in slots `v` is: its tag, or the one that no variant names.
    pub(super) fn enum_int(&mut self, v: Vec<Operand>, s: &Shape) -> Operand {
        let (named, at, fields) = s.variant(UNNAMED).expect(ADDED);
        let value = self.converted(v[at].clone(), fields[0].1.tys()[0], LONG);
        let is = vec![v[0].clone(), Operand::Int(named)];
        let is = self.scalar_op(ScalarOp::Eq, I64, is);
        self.pick(is, value, v[0].clone())
    }

    /// `n` of type `from` as a `to` that holds it.
    fn converted(&mut self, n: Operand, from: Ty, to: IntTy) -> Operand {
        let dst = self.local(Ty::Int(to));
        self.emit(Inst::Scalar {
            dst: Some(dst),
            op: ScalarOp::WrapAs(to),
            ty: from,
            args: vec![n],
        });
        Operand::Local(dst)
    }

    /// The C enum of shape `s` whose integer, a `t` in C, is `n` of type `ty`.
    fn enum_value(&mut self, n: Operand, ty: Ty, t: IntTy, s: &Shape) -> Vec<Operand> {
        let named = Operand::Int(s.variant(UNNAMED).expect(ADDED).0);
        let (tag, value) = (
            self.converted(n.clone(), ty, LONG),
            self.converted(n, ty, t),
        );
        let from = self.scalar_op(ScalarOp::Le, I64, vec![Operand::Int(0), tag.clone()]);
        let to = self.scalar_op(ScalarOp::Lt, I64, vec![tag.clone(), named.clone()]);
        let is = self.scalar_op(ScalarOp::And, Ty::Bool, vec![from, to]);
        vec![self.pick(is, tag, named), value]
    }

    /// The address that an `Option[Ptr[T]]` crosses as: NULL for `None` (12.4).
    fn nullable_arg(&mut self, a: &y::Atom) -> R<Operand> {
        if matches!(a, y::Atom::Name(n, _) if !self.names.contains_key(n)) {
            return Ok(Operand::Int(0));
        }
        let (v, s) = self.atom_any(a)?;
        self.nullable(v, &s)
    }

    /// The address that the `Option[Ptr[T]]` in slots `v` crosses as.
    pub(super) fn nullable(&mut self, v: Vec<Operand>, s: &Shape) -> R<Operand> {
        let Some((some, at, _)) = s.variant("Some") else {
            return unsupported("a nullable pointer of this shape");
        };
        let some = vec![v[0].clone(), Operand::Int(some)];
        let some = self.scalar_op(ScalarOp::Eq, I64, some);
        Ok(self.pick(some, v[at].clone(), Operand::Int(0)))
    }

    /// Writes `Ok` of the result `raw` to `dst`, or `Err(SysError { code })` when the
    /// call, whose first result register is `r`, failed by `fails` (RFC 0135 D1). The code was saved right after the call.
    fn checked_result(
        &mut self,
        dst: &Var,
        ext: &crate::ffi::ExternFn,
        fails: Fails,
        r: Local,
        raw: Raw,
    ) -> R<()> {
        let ty = self.locals[r as usize];
        let ds = dst.shape.clone();
        let code_ty = match ds.variant("Err").and_then(|(_, _, fs)| fs.first()) {
            Some((_, Shape::Rec(_, fields))) => match fields.as_slice() {
                [(f, Shape::Scalar(t @ Ty::Int(_)))] if f == "code" => *t,
                _ => return unsupported("an `SysError` of this shape"),
            },
            _ => return unsupported("a failing extern call without a `Result`"),
        };
        let Ty::Int(code_int) = code_ty else {
            unreachable!("matched an integer")
        };
        let failed = match fails {
            Fails::When(v) => self.scalar_op(
                ScalarOp::Eq,
                ty,
                vec![Operand::Local(r), Operand::Int(v.into())],
            ),
            Fails::Null => {
                self.scalar_op(ScalarOp::Eq, I64, vec![Operand::Local(r), Operand::Int(0)])
            }
            Fails::Set => {
                let c = self.rt(RtFn::FfiCode, I64, Vec::new());
                self.scalar_op(ScalarOp::Ne, I64, vec![c, Operand::Int(0)])
            }
        };
        let (err, good) = self.branch(failed);
        let join = self.block_new();
        let locals = dst.locals.clone();
        self.cur = err;
        let code = self.rt(RtFn::FfiCode, I64, Vec::new());
        let c = self.local(code_ty);
        self.emit(Inst::Scalar {
            dst: Some(c),
            op: ScalarOp::WrapAs(code_int),
            ty: I64,
            args: vec![code],
        });
        self.copy_to(
            &locals,
            Self::variant_value(&ds, "Err", vec![Operand::Local(c)]),
        );
        self.goto(join);
        self.cur = good;
        let ok = ds.variant("Ok").and_then(|(_, _, fs)| fs.first());
        let ok = ok.map_or(Shape::Scalar(Ty::Unit), |(_, s)| s.clone());
        let v = self.c_result(ext.ret, raw, &ok);
        self.copy_to(&locals, Self::variant_value(&ds, "Ok", v));
        self.goto(join);
        Ok(())
    }

    /// The address of the first element of the view `a` and its length: what the integer slot
    /// `slot` of a call of `ext` gets, and what a count bound to the view does.
    fn view_arg(
        &mut self,
        a: &y::Atom,
        ext: &crate::ffi::ExternFn,
        slot: usize,
        name: &str,
    ) -> R<(Operand, Operand)> {
        let (v, shape) = self.atom_any(a)?;
        let mut views = ext.plan.iter().flat_map(|p| p.views());
        let c = views.find(|(i, ..)| *i == slot).map(|(_, e, _)| e);
        let m = match (&shape, c) {
            (Shape::View(e), Some(c)) => {
                let m = self.types.layouts.mem(e);
                lies_as_c(&m, c).then_some(m)
            }
            _ => None,
        };
        let Some(m) = m else {
            return unsupported(format!(
                "a view argument of `{name}` whose elements C lays out otherwise"
            ));
        };
        let block = self.view_block(&v);
        let at = self.element_address(block, v[1].clone(), m.elem.size.into());
        // An empty list may have no block, and C takes no null pointer for an array.
        let none = self.scalar_op(ScalarOp::Eq, I64, vec![at.clone(), Operand::Int(0)]);
        let first = self.pick(none, Operand::Int(8), at);
        Ok((first, v[2].clone()))
    }

    /// The address of the first element of the block that the view `v` borrows: a list's, or for
    /// a `View[u8]` maybe a `bytes`'s.
    fn view_block(&mut self, v: &[Operand]) -> Operand {
        let Some(kind) = v.get(3) else {
            return self.rt(RtFn::ListData, I64, vec![v[0].clone()]);
        };
        let at = self.local(I64);
        let bytes = self.scalar_op(ScalarOp::Eq, I64, vec![kind.clone(), Operand::Int(1)]);
        let (yes, no) = self.branch(bytes);
        let join = self.block_new();
        for (block, f) in [(yes, RtFn::BytesData), (no, RtFn::ListData)] {
            self.cur = block;
            let src = self.rt(f, I64, vec![v[0].clone()]);
            self.emit(Inst::Copy { dst: at, src });
            self.goto(join);
        }
        self.cur = join;
        Operand::Local(at)
    }

    /// Fills each count of `words` with the common length, in `lens`, of the views it counts: a
    /// `contract` panic when they differ, and a `conversion` one for a length its C type cannot
    /// hold (R1281).
    fn fill_counts(
        &mut self,
        ext: &crate::ffi::ExternFn,
        lens: &HashMap<usize, Operand>,
        words: &mut [Operand],
    ) {
        let Some(plan) = &ext.plan else { return };
        for (i, s) in &plan.slots {
            let Slot::Count { views, .. } = s else {
                continue;
            };
            let first = lens[&views[0]].clone();
            for v in &views[1..] {
                let same = vec![first.clone(), lens[v].clone()];
                let same = self.scalar_op(ScalarOp::Eq, I64, same);
                self.check_fields(same, "contract", Vec::new());
            }
            words[*i] = first;
        }
        for (i, p) in ext.int_slots() {
            if let Scalar::Count(t) = p
                && t.bits < 64
            {
                let max = Operand::Int(t.range().1);
                let fits = self.scalar_op(ScalarOp::Le, I64, vec![words[i].clone(), max]);
                self.check_fields(fits, "conversion", Vec::new());
            }
        }
    }
}

/// Whether a value that lies in memory as `m` is the C element `c`.
pub(super) fn lies_as_c(m: &crate::layout::Mem, c: &Elem) -> bool {
    m.exact
        && m.elem.size as usize == c.size
        && c.fields.iter().all(|f| {
            (m.cells.get(f.word)).is_some_and(|at| {
                (at.cell.offset as usize, usize::from(at.cell.size)) == (f.offset, f.c.size())
            })
        })
}

/// The next argument a call passes; the caller checked their number.
fn next_arg<'a>(args: &mut impl Iterator<Item = &'a y::Atom>) -> R<&'a y::Atom> {
    match args.next() {
        Some(a) => Ok(a),
        None => unsupported("an extern call with too few arguments"),
    }
}
