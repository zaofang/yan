//! Values that cross to C in memory (12.7, RFC 0265): a value is read from and written to the form
//! that `crate::ffi::form` gives its type. What C gets is a copy of its own, in blocks of `rt.alloc`
//! that the export's `_free` function gives back.

use super::view::U8;
use super::*;
use crate::ffi::Scalar;
use crate::ffi::form::{CAP, Export, Form, LEN, Passed, U32, offsets};

/// The shapes of the fields of a record or a tuple.
fn parts(s: &Shape) -> Vec<&Shape> {
    match s {
        Shape::Rec(_, fs) => fs.iter().map(|(_, s)| s).collect(),
        Shape::Tuple(ss) => ss.iter().collect(),
        s => vec![s],
    }
}

const TAG: &str = "the tag that C passed names no variant";
const CHAR: &str = "the `char` that C passed is no Unicode scalar value";

impl Fn<'_, '_> {
    fn c_load(&mut self, p: &Operand, at: u32, size: u32, t: Ty) -> Operand {
        let dst = self.local(t);
        self.emit(Inst::Load {
            dst,
            ptr: p.clone(),
            at: Cell::new(at, size as u8),
        });
        Operand::Local(dst)
    }

    fn c_store(&mut self, p: &Operand, at: u32, size: u32, v: Operand) {
        self.store(p, std::iter::once(Cell::new(at, size as u8)), vec![v]);
    }

    /// The type of the register that holds the scalar `c` as C keeps it in memory.
    fn c_memory(c: Scalar, s: &Shape) -> Ty {
        match c {
            Scalar::Int(t) | Scalar::Enum(t) => Ty::Int(t),
            Scalar::Bool => U8,
            _ => s.tys()[0],
        }
    }

    /// The value of shape `s` that C has as `f` at `p` and `at`. It owns what it holds.
    fn c_read(&mut self, f: &Form, s: &Shape, p: &Operand, at: u32) -> R<Vec<Operand>> {
        Ok(match f {
            Form::Unit => s.tys().into_iter().map(|_| Operand::Unit).collect(),
            Form::Scalar(c) => {
                let t = match c {
                    Scalar::NullablePtr => Ty::Ptr,
                    c => Self::c_memory(*c, s),
                };
                let v = self.c_load(p, at, f.layout().0, t);
                self.c_value(Some(*c), v, s)
            }
            Form::Char | Form::Tag(_) => {
                let v = self.c_load(p, at, 4, Ty::Int(U32));
                self.register_from_c(f, s, v)
            }
            Form::Text => {
                let data = self.c_load(p, at, 8, Ty::Ptr);
                let n = self.c_load(p, at + LEN, 8, I64);
                vec![self.text_from_c(data, n)]
            }
            Form::List(e) => {
                let Shape::List(es) = s else {
                    unreachable!("the form of a list")
                };
                let data = self.c_load(p, at, 8, Ty::Ptr);
                let n = self.c_load(p, at + LEN, 8, I64);
                self.length_of_c(&n);
                vec![self.list_from_c(e, es, data, n)?]
            }
            Form::Option(e) => {
                let has = self.c_load(p, at, 1, U8);
                let has = self.scalar_op(ScalarOp::Ne, U8, vec![has, Operand::Int(0)]);
                let out = self.var(s.clone());
                let (yes, no) = self.branch(has);
                let join = self.block_new();
                self.cur = no;
                self.copy_to(&out.locals, Self::variant_value(s, "None", Vec::new()));
                self.goto(join);
                self.cur = yes;
                let (_, _, fs) = s.variant("Some").expect("an `Option`");
                let of = fs[0].1.clone();
                let v = self.c_read(e, &of, p, at + offsets(std::slice::from_ref(e), 1).0[0])?;
                self.copy_to(&out.locals, Self::variant_value(s, "Some", v));
                self.goto(join);
                Self::ops(&out)
            }
            Form::Struct(fs) => {
                let mut out = Vec::new();
                for ((f, s), off) in fs.iter().zip(parts(s)).zip(offsets(fs, 0).0) {
                    out.extend(self.c_read(f, s, p, at + off)?);
                }
                out
            }
            Form::Sum(vs) => {
                let Shape::Sum(_, shapes) = s else {
                    unreachable!("the form of a sum")
                };
                let tag = self.tag_from_c(p, at, vs.len());
                let out = self.var(s.clone());
                let join = self.block_new();
                let union = f.union_at();
                self.each_tag(tag, vs.len(), |me, k| {
                    let (name, fields) = &shapes[k];
                    let mut v = Vec::new();
                    for ((f, (_, s)), off) in vs[k].iter().zip(fields).zip(offsets(&vs[k], union).0)
                    {
                        v.extend(me.c_read(f, s, p, at + off)?);
                    }
                    me.copy_to(&out.locals, Self::variant_value(s, name, v));
                    me.finish(Term::Jump(join));
                    Ok(())
                })?;
                self.cur = join;
                Self::ops(&out)
            }
        })
    }

    /// Runs `arm` for the variant that `tag`, which is below `n`, names. Each arm ends its block.
    fn each_tag(
        &mut self,
        tag: Operand,
        n: usize,
        mut arm: impl FnMut(&mut Self, usize) -> R<()>,
    ) -> R<()> {
        for k in 0..n {
            if k + 1 < n {
                let args = vec![tag.clone(), Operand::Int(k as i128)];
                let is = self.scalar_op(ScalarOp::Eq, I64, args);
                let (yes, no) = self.branch(is);
                self.cur = yes;
                arm(self, k)?;
                self.cur = no;
            } else {
                arm(self, k)?;
            }
        }
        Ok(())
    }

    /// A `conversion` panic that says `what` is wrong with what C passed, unless `ok`.
    fn expect_of_c(&mut self, ok: Operand, what: &str) {
        let msg = self.lit(what);
        self.check_text(ok, "conversion", Vec::new(), Some(msg));
    }

    fn length_of_c(&mut self, n: &Operand) {
        let ok = self.scalar_op(ScalarOp::Le, I64, vec![Operand::Int(0), n.clone()]);
        self.expect_of_c(ok, "the length that C passed is below 0");
    }

    /// The tag at `p` and `at` of a sum of `n` variants.
    fn tag_from_c(&mut self, p: &Operand, at: u32, n: usize) -> Operand {
        let t = self.c_load(p, at, 4, Ty::Int(U32));
        self.c_below(t, n as i128, TAG)
    }

    /// `v`, a `uint32_t` of C's, as an `int` below `n`; else a `conversion` panic that says `what`.
    fn c_below(&mut self, v: Operand, n: i128, what: &str) -> Operand {
        let r = self.local(I64);
        self.emit(Inst::Copy { dst: r, src: v });
        let args = vec![Operand::Local(r), Operand::Int(n)];
        let ok = self.scalar_op(ScalarOp::Lt, I64, args);
        self.expect_of_c(ok, what);
        Operand::Local(r)
    }

    /// The value of shape `s` that C passed in a register as `f`.
    fn register_from_c(&mut self, f: &Form, s: &Shape, v: Operand) -> Vec<Operand> {
        match f {
            Form::Scalar(c) => {
                let v = self.narrowed(*c, v);
                self.c_value(Some(*c), v, s)
            }
            Form::Char => {
                let v = self.narrowed(Scalar::Int(U32), v);
                let v = self.c_below(v, 0x11_0000, CHAR);
                let low = self.scalar_op(ScalarOp::Lt, I64, vec![v.clone(), Operand::Int(0xD800)]);
                let high = self.scalar_op(ScalarOp::Ge, I64, vec![v.clone(), Operand::Int(0xE000)]);
                let low = self.pick(low, Operand::Int(1), Operand::Int(0));
                let ok = self.pick(high, Operand::Int(1), low);
                let ok = self.scalar_op(ScalarOp::Ne, I64, vec![ok, Operand::Int(0)]);
                self.expect_of_c(ok, CHAR);
                vec![v]
            }
            Form::Tag(n) => {
                let v = self.narrowed(Scalar::Int(U32), v);
                vec![self.c_below(v, (*n).into(), TAG)]
            }
            _ => unreachable!("a form that no register holds"),
        }
    }

    /// A `Str` with the `n` bytes at `data`, which must be UTF-8.
    fn text_from_c(&mut self, data: Operand, n: Operand) -> Operand {
        let t = self.rt(RtFn::StrOfC, Ty::Ptr, vec![data, n]);
        let ok = self.scalar_op(ScalarOp::Ne, I64, vec![t.clone(), Operand::Int(0)]);
        self.expect_of_c(
            ok,
            "the text that C passed is not UTF-8 or has a length below 0",
        );
        t
    }

    /// A list of the `n` values of form `e` at `data`.
    fn list_from_c(&mut self, e: &Form, es: &Shape, data: Operand, n: Operand) -> R<Operand> {
        if e.is_plain() {
            let view = self.lent_by_c(es, data, n);
            let l = self.rt(RtFn::ListCopy, Ty::Ptr, vec![view.clone()]);
            self.free(RtFn::ListFree, view);
            return Ok(l);
        }
        let l = self.list_new(es);
        let stride = e.layout().0;
        self.each(n, |me, k| {
            let p = me.element_address(data.clone(), k, stride.into());
            let v = me.c_read(e, es, &p, 0)?;
            me.append(&l, es, v);
            Ok(())
        })?;
        Ok(l)
    }

    /// A list block whose elements are the `n` at `data`, which stay C's.
    fn lent_by_c(&mut self, es: &Shape, data: Operand, n: Operand) -> Operand {
        debug_assert!(
            self.types
                .layouts
                .mem(es)
                .cells
                .iter()
                .all(|c| c.is_plain())
        );
        let l = self.list_new(es);
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::ListLend,
            args: vec![l.clone(), data, n],
        });
        l
    }

    /// Writes `v` of shape `s` as `f` at `p` and `at`. What `v` holds is gone then.
    fn c_write(&mut self, f: &Form, s: &Shape, v: &[Operand], p: &Operand, at: u32) -> R<()> {
        match f {
            Form::Unit => {}
            Form::Scalar(_) | Form::Char | Form::Tag(_) => {
                let v = self.register_to_c(f, s, v.to_vec())?;
                self.c_store(p, at, f.layout().0, v);
            }
            Form::Text => {
                let n = self.rt(RtFn::ByteLen, I64, vec![v[0].clone()]);
                let data = self.rt(RtFn::StrToC, Ty::Ptr, vec![v[0].clone()]);
                self.free(RtFn::StrFree, v[0].clone());
                self.run_to_c(p, at, data, n);
            }
            Form::List(e) => {
                let Shape::List(es) = s else {
                    unreachable!("the form of a list")
                };
                let l = v[0].clone();
                let n = self.rt(RtFn::ListLen, I64, vec![l.clone()]);
                let stride = e.layout().0;
                let args = vec![n.clone(), Operand::Int(stride.into())];
                let bytes = self.scalar_op(ScalarOp::MulChecked, I64, args);
                // One word more, so that no block has none.
                let words = self.scalar_op(ScalarOp::Shr, I64, vec![bytes, Operand::Int(3)]);
                let words = vec![words, Operand::Int(1)];
                let words = self.scalar_op(ScalarOp::AddChecked, I64, words);
                let data = self.rt(RtFn::Alloc, Ty::Ptr, vec![words]);
                self.each(n.clone(), |me, k| {
                    let from = me.elem_at(l.clone(), k.clone(), es);
                    let v = me.read(&from, es);
                    let to = me.element_address(data.clone(), k, stride.into());
                    me.c_write(e, es, &v, &to, 0)
                })?;
                self.free(RtFn::ListFree, l);
                self.run_to_c(p, at, data, n);
            }
            Form::Option(e) => {
                let (some, first, fs) = s.variant("Some").expect("an `Option`");
                let of = fs[0].1.clone();
                let is = vec![v[0].clone(), Operand::Int(some)];
                let is = self.scalar_op(ScalarOp::Eq, I64, is);
                let (yes, no) = self.branch(is);
                let join = self.block_new();
                self.cur = no;
                self.c_store(p, at, 1, Operand::Int(0));
                self.goto(join);
                self.cur = yes;
                self.c_store(p, at, 1, Operand::Int(1));
                let off = offsets(std::slice::from_ref(e), 1).0[0];
                self.c_write(e, &of, &v[first..first + of.width()], p, at + off)?;
                self.goto(join);
            }
            Form::Struct(fs) => {
                let mut first = 0;
                for ((f, s), off) in fs.iter().zip(parts(s)).zip(offsets(fs, 0).0) {
                    let n = s.width();
                    self.c_write(f, s, &v[first..first + n], p, at + off)?;
                    first += n;
                }
            }
            Form::Sum(vs) => {
                let Shape::Sum(_, shapes) = s else {
                    unreachable!("the form of a sum")
                };
                self.c_store(p, at, 4, v[0].clone());
                let (join, union) = (self.block_new(), f.union_at());
                self.each_tag(v[0].clone(), vs.len(), |me, k| {
                    let (_, mut first, fields) = s.variant(&shapes[k].0).expect("a variant");
                    for ((f, (_, s)), off) in vs[k].iter().zip(fields).zip(offsets(&vs[k], union).0)
                    {
                        let n = s.width();
                        me.c_write(f, s, &v[first..first + n], p, at + off)?;
                        first += n;
                    }
                    me.finish(Term::Jump(join));
                    Ok(())
                })?;
                self.cur = join;
            }
        }
        Ok(())
    }

    /// `v` of shape `s` in the register that C reads `f` from.
    fn register_to_c(&mut self, f: &Form, s: &Shape, v: Vec<Operand>) -> R<Operand> {
        Ok(match f {
            Form::Scalar(Scalar::NullablePtr) => self.nullable(v, s)?,
            Form::Scalar(Scalar::Bool) => self.pick(v[0].clone(), Operand::Int(1), Operand::Int(0)),
            Form::Scalar(Scalar::Enum(_)) => self.enum_int(v, s),
            _ => v[0].clone(),
        })
    }

    /// Writes `{data, n, n}`.
    fn run_to_c(&mut self, p: &Operand, at: u32, data: Operand, n: Operand) {
        self.c_store(p, at, 8, data);
        self.c_store(p, at + LEN, 8, n.clone());
        self.c_store(p, at + CAP, 8, n);
    }

    /// Frees what the `f` at `p` and `at` holds.
    fn free_c(&mut self, f: &Form, p: &Operand, at: u32) -> R<()> {
        if !f.owns() {
            return Ok(());
        }
        match f {
            Form::Text | Form::List(_) => {
                let data = self.c_load(p, at, 8, Ty::Ptr);
                let some = vec![data.clone(), Operand::Int(0)];
                let some = self.scalar_op(ScalarOp::Ne, I64, some);
                let (yes, join) = self.branch(some);
                self.cur = yes;
                if let Form::List(e) = f
                    && e.owns()
                {
                    let n = self.c_load(p, at + LEN, 8, I64);
                    self.each(n, |me, k| {
                        let p = me.element_address(data.clone(), k, e.layout().0.into());
                        me.free_c(e, &p, 0)
                    })?;
                }
                self.free(RtFn::EnvFree, data);
                // A second call finds nothing.
                self.run_to_c(p, at, Operand::Int(0), Operand::Int(0));
                self.goto(join);
            }
            Form::Option(e) => {
                let has = self.c_load(p, at, 1, U8);
                let has = self.scalar_op(ScalarOp::Ne, U8, vec![has, Operand::Int(0)]);
                let (yes, join) = self.branch(has);
                self.cur = yes;
                self.free_c(e, p, at + offsets(std::slice::from_ref(e), 1).0[0])?;
                self.goto(join);
            }
            Form::Struct(fs) => {
                for (f, off) in fs.iter().zip(offsets(fs, 0).0) {
                    self.free_c(f, p, at + off)?;
                }
            }
            Form::Sum(vs) => {
                let tag = self.tag_from_c(p, at, vs.len());
                let (join, union) = (self.block_new(), f.union_at());
                self.each_tag(tag, vs.len(), |me, k| {
                    for (f, off) in vs[k].iter().zip(offsets(&vs[k], union).0) {
                        me.free_c(f, p, at + off)?;
                    }
                    me.finish(Term::Jump(join));
                    Ok(())
                })?;
                self.cur = join;
            }
            _ => {}
        }
        Ok(())
    }

    /// The registers that C passes an export its arguments in.
    pub(super) fn export_params(&mut self, x: &Export) -> Vec<Local> {
        let mut out = Vec::new();
        if x.takes_world() {
            out.push(self.local(Ty::Ptr));
        }
        for p in &x.params {
            match p {
                Passed::Granted { .. } => {}
                Passed::Register(f) => out.push(self.local(passed(f))),
                Passed::View(_) => out.extend([self.local(Ty::Ptr), self.local(I64)]),
                Passed::Address { .. } => out.push(self.local(Ty::Ptr)),
            }
        }
        out.extend(x.by_address().map(|_| self.local(Ty::Ptr)));
        out
    }

    /// Calls function `f` of the program with what C passed in `params`, and gives its result to C;
    /// the type that C gets.
    pub(super) fn export_call(&mut self, x: &Export, f: FuncId, params: &[Local]) -> R<Ty> {
        let of = self.sig(f);
        let mut params = params.iter().map(|l| Operand::Local(*l));
        let mut next = || params.next().expect("a register for each");
        let (mut args, mut after) = (Vec::new(), Vec::new());
        // The handlers are the first parameters. Every grant is there before C's arguments are read.
        let world = x.takes_world().then(&mut next);
        for p in &x.params {
            if let Passed::Granted { cap, served } = p
                && let (Some(cap), Some(world)) = (cap, &world)
            {
                let cap = self.lit(cap);
                let h = self.rt(RtFn::WorldHandler, I64, vec![world.clone(), cap]);
                args.extend(served.then_some(h));
            }
        }
        let values = (x.params.iter()).filter(|p| !matches!(p, Passed::Granted { .. }));
        for (p, (_, s)) in values.zip(&of.params[args.len()..]) {
            match p {
                Passed::Granted { .. } => {}
                Passed::Register(f) => {
                    let v = next();
                    args.extend(self.register_from_c(f, s, v));
                }
                Passed::View(e) => {
                    let (data, n) = (next(), next());
                    self.length_of_c(&n);
                    args.extend(self.view_from_c(e.as_ref(), s, data, n, &mut after)?);
                }
                Passed::Address { of, taken } => {
                    let p = next();
                    let v = self.c_read(of, s, &p, 0)?;
                    match taken {
                        true => self.free_c(of, &p, 0)?,
                        false if of.owns() => after.push((s.clone(), v.clone())),
                        false => {}
                    }
                    args.extend(v);
                }
            }
        }
        let r = self.var(of.ret.clone());
        self.emit(Inst::Call {
            dst: r.locals.clone(),
            func: f,
            args,
        });
        for (s, v) in after {
            self.glue(&s, &v);
        }
        let v = Self::ops(&r);
        let out: Vec<Operand> = x.by_address().map(|_| next()).collect();
        let Some(err) = &x.fails else {
            let Some(p) = out.first() else {
                let (v, t) = match x.ret {
                    Form::Unit => (Operand::Unit, Ty::Unit),
                    _ => (self.register_to_c(&x.ret, &of.ret, v)?, returned(&x.ret)),
                };
                self.finish(Term::Return(vec![v]));
                return Ok(t);
            };
            self.out_to_c(&x.ret, &of.ret, &v, p)?;
            self.finish(Term::Return(vec![Operand::Unit]));
            return Ok(Ty::Unit);
        };
        let field = |name: &str| {
            let (tag, at, fs) = of.ret.variant(name).expect("a `Result`");
            let s = fs[0].1.clone();
            (tag, v[at..at + s.width()].to_vec(), s)
        };
        let (tag, ok, oks) = field("Ok");
        let (_, bad, bads) = field("Err");
        let is = self.scalar_op(ScalarOp::Eq, I64, vec![v[0].clone(), Operand::Int(tag)]);
        let (yes, no) = self.branch(is);
        self.cur = yes;
        if x.ret != Form::Unit {
            self.out_to_c(&x.ret, &oks, &ok, &out[0])?;
        }
        self.finish(Term::Return(vec![Operand::Int(0)]));
        self.cur = no;
        let status = match err {
            Form::Sum(_) | Form::Tag(_) => {
                let args = vec![bad[0].clone(), Operand::Int(1)];
                self.scalar_op(ScalarOp::AddChecked, I64, args)
            }
            _ => Operand::Int(1),
        };
        if !matches!(err, Form::Tag(_)) {
            let p = out.last().expect("where the error goes");
            self.out_to_c(err, &bads, &bad, p)?;
        }
        self.finish(Term::Return(vec![status]));
        Ok(I64)
    }

    /// Writes `v` where C says, or drops it where C says nowhere.
    fn out_to_c(&mut self, f: &Form, s: &Shape, v: &[Operand], p: &Operand) -> R<()> {
        let some = vec![p.clone(), Operand::Int(0)];
        let some = self.scalar_op(ScalarOp::Ne, I64, some);
        let (yes, no) = self.branch(some);
        let join = self.block_new();
        self.cur = no;
        self.glue(s, v);
        self.goto(join);
        self.cur = yes;
        self.c_write(f, s, v, p, 0)?;
        self.goto(join);
        Ok(())
    }

    /// The view of shape `s` of the `n` elements at `data`. What the call leaves to drop goes to
    /// `after`.
    fn view_from_c(
        &mut self,
        e: Option<&Form>,
        s: &Shape,
        data: Operand,
        n: Operand,
        after: &mut Vec<(Shape, Vec<Operand>)>,
    ) -> R<Vec<Operand>> {
        let Some(e) = e else {
            let t = self.text_from_c(data, n.clone());
            after.push((Shape::Str, vec![t.clone()]));
            return Ok(vec![t, Operand::Int(0), n]);
        };
        let Shape::View(es) = s else {
            return unsupported("a view of this shape in an exported function");
        };
        let l = match e.is_plain() {
            true => self.lent_by_c(es, data, n.clone()),
            false => self.list_from_c(e, es, data, n.clone())?,
        };
        after.push((Shape::List(es.clone()), vec![l.clone()]));
        let mut v = vec![l, Operand::Int(0), n];
        if Shape::byte_elems(es) {
            v.push(Operand::Int(0));
        }
        Ok(v)
    }

    /// The `_free` function of an export whose result, or error, is an `f`.
    pub(super) fn export_free(&mut self, f: &Form, p: Local) -> R<Ty> {
        self.free_c(f, &Operand::Local(p), 0)?;
        self.finish(Term::Return(vec![Operand::Unit]));
        Ok(Ty::Unit)
    }
}

/// The type of the register that C gets an `f` in.
fn returned(f: &Form) -> Ty {
    match f {
        Form::Scalar(Scalar::Int(t)) => Ty::Int(*t),
        Form::Scalar(Scalar::F64) => Ty::F64,
        _ => I64,
    }
}

/// The type of the register that C passes an `f` in. What is above a narrower value is anything.
fn passed(f: &Form) -> Ty {
    match f {
        Form::Scalar(c) => super::callback::c_type(*c),
        _ => I64,
    }
}
