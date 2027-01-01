//! Closures passed to C (12.5, 12.7, RFC 0240). A callback crosses as `{fn, ctx}`, and an
//! `escaping` one as `{fn, ctx, drop}`. The context is a block that holds the closure's code and
//! environment. `fn` is an entry with the C signature the extern item declares and the context
//! last; it calls the closure. `drop` takes the context and drops the closure with it. C calls
//! both through their C-ABI entry ([`Operand::CFunc`]).

use super::*;
use crate::ffi::{Callback, Scalar};

/// A function made for C to call.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Entry {
    /// Calls a closure of the shape.
    Call(Callback, Shape),
    /// Drops one.
    Drop(Shape),
    /// Calls a function of the program, which C knows by name (`export.rs`).
    Export(Callback, FuncId),
}

impl Mono<'_> {
    pub(super) fn c_entry(&mut self, e: Entry) -> FuncId {
        if let Some(id) = self.callbacks.get(&e) {
            return *id;
        }
        let id = self.sigs.len() as FuncId;
        // Only C calls it, so no Yan call reads its signature.
        self.sigs.push(Sig {
            params: Vec::new(),
            ok: Shape::Scalar(Ty::Unit),
            ret: Shape::Scalar(Ty::Unit),
            fails: false,
        });
        self.todo.push(Todo::Callback(e.clone()));
        self.callbacks.insert(e, id);
        id
    }
}

impl Fn<'_, '_> {
    /// The C arguments for the closure `a`, passed as a callback of signature `sig`. A scoped
    /// one is lent, and the caller frees its context after the call; C owns an escaping one.
    pub(super) fn callback_arg(
        &mut self,
        a: &y::Atom,
        sig: &Callback,
        escaping: bool,
    ) -> R<Vec<Operand>> {
        let (v, s) = self.atom_any(a)?;
        if !matches!(&s, Shape::Fn(ps, _) if ps.len() == sig.params.len()) {
            return unsupported("a callback argument that is not a function of its parameters");
        }
        let context = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(2)]);
        self.write(&At::Words(context.clone(), 0), v);
        let call = self.entry_id(Entry::Call(sig.clone(), s.clone()));
        let mut out = vec![Operand::CFunc(call), context];
        if escaping {
            out.push(Operand::CFunc(self.entry_id(Entry::Drop(s))));
        }
        Ok(out)
    }

    fn entry_id(&mut self, e: Entry) -> FuncId {
        self.mono.borrow_mut().c_entry(e)
    }

    pub(super) fn callback(mut self, e: &Entry) -> R<Func> {
        let sig = match e {
            Entry::Call(sig, _) | Entry::Export(sig, _) => sig.params.clone(),
            Entry::Drop(_) => Vec::new(),
        };
        let mut params: Vec<Local> = sig.iter().map(|c| self.local(c_type(*c))).collect();
        let values = params.len();
        if !matches!(e, Entry::Export(..)) {
            params.push(self.local(Ty::Ptr));
        }
        let context = Operand::Local(params.last().copied().unwrap_or_default());
        self.cur = self.block_new();
        let (name, ret) = match e {
            Entry::Call(sig, s) => (
                "callback",
                self.callback_call(sig, s, &params[..values], &context)?,
            ),
            Entry::Drop(s) => {
                let closure = self.read(&At::Words(context.clone(), 0), s);
                self.glue(s, &closure);
                self.free(RtFn::EnvFree, context);
                self.finish(Term::Return(vec![Operand::Unit]));
                ("callback.drop", Ty::Unit)
            }
            Entry::Export(sig, f) => ("export", self.export_call(sig, *f, &params)?),
        };
        Ok(Func {
            unsafe_fn: false,
            allocator: None,
            name: name.into(),
            params: params.len() as u32,
            inout: Vec::new(),
            ret: vec![ret],
            locals: self.locals,
            pinned: self.pinned,
            blocks: self.blocks,
        })
    }

    /// `p`, a register that C passed as `c`: the bits above the value's own are unspecified.
    fn narrowed(&mut self, c: Scalar, p: Operand) -> Operand {
        let t = match c {
            c if let Some(t) = c.int().filter(|t| t.bits < 64) => t,
            Scalar::Bool => IntTy {
                bits: 8,
                signed: false,
            },
            _ => return p,
        };
        let r = self.local(Ty::Int(t));
        self.emit(Inst::Scalar {
            dst: Some(r),
            op: ScalarOp::WrapAs(t),
            ty: I64,
            args: vec![p],
        });
        Operand::Local(r)
    }

    /// Calls the closure of shape `s` in `context` with what C passed in `params`, and returns
    /// its result to C; the result's type.
    fn callback_call(
        &mut self,
        sig: &Callback,
        s: &Shape,
        params: &[Local],
        context: &Operand,
    ) -> R<Ty> {
        let Shape::Fn(shapes, ret) = s else {
            unreachable!("checked where the callback was passed")
        };
        let closure = self.read(&At::Words(context.clone(), 0), s);
        let mut args = vec![closure[1].clone()];
        let mut tys = vec![Ty::Ptr];
        for ((c, p), s) in sig.params.iter().zip(params).zip(shapes) {
            tys.extend(s.tys());
            // Only the runtime passes a `str`, as its block (`abort.rs`).
            if matches!(s, Shape::Str) {
                args.push(Operand::Local(*p));
                continue;
            }
            let p = self.narrowed(*c, Operand::Local(*p));
            args.extend(self.c_value(Some(*c), p, s));
        }
        let r = self.var((**ret).clone());
        self.emit(Inst::CallIndirect {
            dst: r.locals.clone(),
            code: closure[0].clone(),
            args,
            params: tys,
            ret: ret.tys(),
        });
        self.hand_to_c(sig, &r)
    }

    /// Calls function `f` of the program with what C passed in `params`, and returns its result to
    /// C; the result's type.
    fn export_call(&mut self, sig: &Callback, f: FuncId, params: &[Local]) -> R<Ty> {
        let of = self.sig(f);
        let mut args = Vec::new();
        for ((c, p), (_, s)) in sig.params.iter().zip(params).zip(&of.params) {
            let p = self.narrowed(*c, Operand::Local(*p));
            args.extend(self.c_value(Some(*c), p, s));
        }
        let r = self.var(of.ret);
        self.emit(Inst::Call {
            dst: r.locals.clone(),
            func: f,
            args,
        });
        self.hand_to_c(sig, &r)
    }

    /// Returns `r` to C; its type there.
    fn hand_to_c(&mut self, sig: &Callback, r: &Var) -> R<Ty> {
        let v = Self::ops(r);
        let v = match sig.ret {
            None => Operand::Unit,
            Some(Scalar::NullablePtr) => self.nullable(v, &r.shape)?,
            Some(Scalar::Bool) => self.pick(v[0].clone(), Operand::Int(1), Operand::Int(0)),
            Some(Scalar::Enum(_)) => self.enum_int(v, &r.shape),
            Some(_) => v[0].clone(),
        };
        self.finish(Term::Return(vec![v]));
        Ok(match sig.ret {
            None => Ty::Unit,
            Some(Scalar::Int(t)) => Ty::Int(t),
            Some(c) => c_type(c),
        })
    }
}

/// The type of the register that a C value `c` comes in.
fn c_type(c: Scalar) -> Ty {
    match c {
        Scalar::Int(t) if t.bits == 64 => Ty::Int(t),
        Scalar::F64 => Ty::F64,
        _ => I64,
    }
}
