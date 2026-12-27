//! Calls of extern functions (12.1, 12.2) in native code: one yan-rt call that resolves the
//! symbol of the block's library, shared with the interpreter.

use super::*;
use crate::ffi::{Fails, Scalar};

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
        if args.len() != ext.args() {
            return unsupported(format!("call of `{name}` with these arguments"));
        }
        let mut args = args.into_iter().map(|(_, a)| a);
        let mut ints = vec![Operand::Int(0); yan_rt::ffi::INTS];
        let mut floats = vec![Operand::F64(0.0); yan_rt::ffi::FLOATS];
        let (mut i, mut f) = (0, 0);
        for p in &ext.params {
            let v = match p {
                // A bound count is filled by yan-rt from its views' lengths (12.5).
                Scalar::Count(_) => Operand::Int(0),
                // A pointer is its address and its provenance; the address crosses.
                Scalar::Ptr => self.atom_any(next_arg(&mut args)?)?.0.swap_remove(0),
                // A view is a `List` block, which yan-rt packs as a C array.
                Scalar::View(_) => self.view_arg(next_arg(&mut args)?, &ext, i, &name)?,
                _ => self.scalar1(next_arg(&mut args)?)?,
            };
            if p.is_int_class() {
                ints[i] = v;
                i += 1;
            } else {
                floats[f] = v;
                f += 1;
            }
        }
        let link = self.lit(&ext.link);
        let sym = self.lit(&ext.symbol);
        let kind = yan_rt::ffi::kind_word(ext.kind(), ext.cstr_mask(), ext.check_bits());
        let mut ops = vec![link, sym, Operand::Int(kind.into())];
        if let Some(plan) = &ext.plan {
            ops.push(self.lit(&plan.encode()));
        }
        ops.extend(ints);
        ops.extend(floats);
        let (rt, ty) = match (ext.ret, ext.plan.is_some()) {
            (Some(Scalar::F64), false) => (RtFn::FfiCallF64, Ty::F64),
            (Some(Scalar::F64), true) => {
                unreachable!("yan_mir::ffi refuses views with an `f64` result")
            }
            (Some(Scalar::Int(t)), false) => (RtFn::FfiCall, Ty::Int(t)),
            (Some(Scalar::Int(t)), true) => (RtFn::FfiCallViews, Ty::Int(t)),
            (_, false) => (RtFn::FfiCall, I64),
            (_, true) => (RtFn::FfiCallViews, I64),
        };
        let r = self.local(ty);
        self.emit(Inst::Rt {
            dst: Some(r),
            f: rt,
            args: ops,
        });
        if let Some(check) = ext.check {
            let Some(dst) = dst else {
                return unsupported(format!("a call of `{name}` whose failure is dropped"));
            };
            self.checked_result(&dst, &ext, check.fails, r, ty)?;
            return Ok(true);
        }
        let locals = dst.map(|v| v.locals).unwrap_or_default();
        let value = Self::extern_value(&ext, r);
        for (d, v) in locals.iter().zip(value) {
            self.emit(Inst::Copy { dst: *d, src: v });
        }
        Ok(true)
    }

    /// The slots of the call's result `r`: a pointer from foreign code has no provenance (6.6).
    fn extern_value(ext: &crate::ffi::ExternFn, r: Local) -> Vec<Operand> {
        match ext.ret {
            None => Vec::new(),
            Some(Scalar::Ptr) => vec![Operand::Local(r), Operand::Int(0)],
            Some(_) => vec![Operand::Local(r)],
        }
    }

    /// Writes `Ok` of the result `r` (of type `ty`) to `dst`, or `Err(SysError { code })` when the
    /// call failed by `fails` (RFC 0135 D1). The code was saved right after the call.
    fn checked_result(
        &mut self,
        dst: &Var,
        ext: &crate::ffi::ExternFn,
        fails: Fails,
        r: Local,
        ty: Ty,
    ) -> R<()> {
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
        let raw = self.rt(RtFn::FfiCode, I64, Vec::new());
        let c = self.local(code_ty);
        self.emit(Inst::Scalar {
            dst: Some(c),
            op: ScalarOp::WrapAs(code_int),
            ty: I64,
            args: vec![raw],
        });
        self.copy_to(
            &locals,
            Self::variant_value(&ds, "Err", vec![Operand::Local(c)]),
        );
        self.goto(join);
        self.cur = good;
        let v = Self::extern_value(ext, r);
        self.copy_to(&locals, Self::variant_value(&ds, "Ok", v));
        self.goto(join);
        Ok(())
    }

    /// The `List` block of a view argument in integer slot `slot`, whose element slots must be
    /// those the plan packs.
    fn view_arg(
        &mut self,
        a: &y::Atom,
        ext: &crate::ffi::ExternFn,
        slot: usize,
        name: &str,
    ) -> R<Operand> {
        let (mut ops, shape) = self.atom_any(a)?;
        let words = ext.plan.as_ref().and_then(|p| {
            p.views()
                .find(|(i, ..)| *i == slot)
                .map(|(_, e, _)| e.words)
        });
        match shape {
            Shape::List(e) if Some(e.width()) == words => Ok(ops.swap_remove(0)),
            _ => unsupported(format!(
                "a view argument of `{name}` that is not a list of its elements"
            )),
        }
    }
}

/// The next argument a call passes; the caller checked their number.
fn next_arg<'a>(args: &mut impl Iterator<Item = &'a y::Atom>) -> R<&'a y::Atom> {
    match args.next() {
        Some(a) => Ok(a),
        None => unsupported("an extern call with too few arguments"),
    }
}
