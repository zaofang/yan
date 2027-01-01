//! A failure as another type (8.1): `std.error.context`, which makes it an `Error` carrying its
//! shown text and the notes, and `?` through a `From` conversion or into `Error` (R432).

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// `Result[T, Error]`, what `context[T, E]` makes of a `Result[T, E]`.
    pub(super) fn context_shape(&mut self, c: &y::Call) -> R<Option<Shape>> {
        let Some(y::TArg::Type(t)) = c.targs.first() else {
            return Ok(None);
        };
        let ok = self.shape(t)?;
        // std's `Error`, its copy beside a module's own `Error` (#4188).
        let err = self.std_named("error", "Error")?;
        Ok(Some(result(ok, err)))
    }

    pub(super) fn error_call(&mut self, c: &y::Call, dst: Option<Var>) -> R<()> {
        let args = Self::value_args(c)?;
        let [(_, r), (_, note)] = args.as_slice() else {
            return unsupported("call of `std.error.context` with these arguments");
        };
        let (rv, rs) = self.atom_any(r)?;
        let note = self.atom_any(note)?.0[0].clone();
        let (Some((_, ok_at, ofs)), Some((_, err_at, efs))) = (rs.variant("Ok"), rs.variant("Err"))
        else {
            return unsupported("`std.error.context` of a non-result");
        };
        let (ok_shape, e) = (ofs[0].1.clone(), efs[0].1.clone());
        if self.types.is_std_rec(&e, "error", "Error") {
            return unsupported("`std.error.context` of an `Error`");
        }
        let Some(d) = dst else {
            return Ok(());
        };
        let ds = d.shape.clone();
        let is_ok = self.scalar_op(ScalarOp::Eq, I64, vec![rv[0].clone(), Operand::Int(0)]);
        let (good, bad) = self.branch(is_ok);
        let join = self.block_new();
        self.cur = good;
        let value = rv[ok_at..ok_at + ok_shape.width()].to_vec();
        self.copy_to(&d.locals.clone(), Self::variant_value(&ds, "Ok", value));
        self.goto(join);
        self.cur = bad;
        let ev = rv[err_at..err_at + e.width()].to_vec();
        let (message, notes) = self.as_error(&ev, &e)?;
        let empty = self.lit("");
        let note = self.rt(RtFn::Concat, Ty::Ptr, vec![note, empty]);
        self.append(&notes, &Shape::Str, vec![note]);
        self.copy_to(
            &d.locals.clone(),
            Self::variant_value(&ds, "Err", vec![message, notes]),
        );
        self.goto(join);
        self.cur = join;
        Ok(())
    }

    /// The message and the empty notes of the failure `ev` of shape `e` as an `Error`; `ev` is
    /// dropped.
    fn as_error(&mut self, ev: &[Operand], e: &Shape) -> R<(Operand, Operand)> {
        let message = self.show(ev, e, false)?;
        self.glue(e, ev);
        Ok((message, self.list_new(&Shape::Str)))
    }

    /// The failure `ev` of shape `e` after `via`, and its shape: a `From` function, or
    /// `std.error.wrap`, which leaves an `Error` as it is.
    pub(super) fn converted_error(
        &mut self,
        via: &[y::Name],
        ev: Vec<Operand>,
        e: &Shape,
    ) -> R<(Vec<Operand>, Shape)> {
        if via == ["std", "error", "wrap"] {
            if self.types.is_std_rec(e, "error", "Error") {
                return Ok((ev, e.clone()));
            }
            let error = self.std_named("error", "Error")?;
            let (message, notes) = self.as_error(&ev, e)?;
            return Ok((vec![message, notes], error));
        }
        let def = self.mono.borrow().by_name.get(&key(via, &[])).copied();
        let Some(def) = def else {
            return unsupported(format!("`?` through `{}`", via.join(".")));
        };
        let func = self.mono.borrow_mut().instance(self.types, def)?;
        let sig = self.sig(func);
        let [(conv, takes)] = sig.params.as_slice() else {
            return unsupported("a `From` function of more than one parameter");
        };
        if takes != e || sig.fails || *conv == y::Conv::Inout {
            return unsupported("`?` through a `From` function of another type");
        }
        let (lent, ret) = (*conv == y::Conv::Let, sig.ret.clone());
        let to = self.var(ret.clone());
        self.emit(Inst::Call {
            dst: to.locals.clone(),
            func,
            args: ev.clone(),
        });
        if lent {
            self.glue(e, &ev);
        }
        Ok((Self::ops(&to), ret))
    }
}
