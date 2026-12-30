//! `Arena` and `Ref[T]` (4.7, 5.5) in native code: an arena is a `yan_rt::arena` block that owns
//! every slot `alloc` hands out; a `Ref` is the address of its slot. Dropping the arena drops each
//! slot's value through the slot's drop thunk and frees all.

use super::actor::Thunk;
use super::*;

impl<'m> Fn<'_, 'm> {
    pub(super) fn arena_call(&mut self, id: registry::Id, c: &y::Call, dst: Option<Var>) -> R<()> {
        let Some((params, result)) = yan_core::arena::signature(id, &c.targs) else {
            return unsupported(format!("invalid type arguments to `{}`", c.path.join(".")));
        };
        let shape_params = params
            .iter()
            .enumerate()
            .map(|(i, (conv, ty))| {
                let shape = match (id, i) {
                    (id::STD_ARENA_ALLOC, 0) => Shape::Arena,
                    (id::STD_ARENA_REF_GET | id::STD_ARENA_REF_SET, 0) => {
                        Shape::Ref(Box::new(self.targ(c)?.expect("validated type argument")))
                    }
                    _ => self.shape(ty)?,
                };
                Ok((*conv, shape))
            })
            .collect::<R<Vec<_>>>()?;
        let result = match id {
            id::STD_ARENA_ARENA => Shape::Arena,
            id::STD_ARENA_ALLOC => Shape::Ref(Box::new(shape_params[1].1.clone())),
            _ => self.shape(&result)?,
        };
        if dst.as_ref().is_some_and(|d| d.shape != result) {
            return unsupported(format!("invalid result type for `{}`", c.path.join(".")));
        }
        let args = Self::value_args(c)?;
        if args.len() != params.len() {
            return unsupported(format!("invalid arity for `{}`", c.path.join(".")));
        }
        for ((actual, atom), (expected, shape)) in args.iter().zip(&shape_params) {
            let matches = match atom {
                y::Atom::Name(n, _) => {
                    self.names.get(n).is_some_and(|v| &v.shape == shape)
                        || (!self.names.contains_key(n) && shape.variant(n).is_some())
                }
                y::Atom::Lit(y::Literal::Int(..), _) => {
                    matches!(shape, Shape::Scalar(Ty::Int(_) | Ty::F64))
                        || time::wide_literal(atom, shape)?.is_some()
                }
                y::Atom::Lit(..) => {
                    time::wide_literal(atom, shape)?.is_some() || self.atom_any(atom)?.1 == *shape
                }
            };
            if actual != expected || !matches {
                return unsupported(format!(
                    "invalid argument type or convention for `{}`",
                    c.path.join(".")
                ));
            }
        }
        let set = |me: &mut Self, v: Vec<Operand>| {
            if let Some(d) = &dst {
                me.copy_to(&d.locals.clone(), v);
            }
        };
        let elem = |me: &Self| -> R<Shape> {
            match me.targ(c)? {
                Some(e) => Ok(e),
                None => unsupported("a `Ref` without its type"),
            }
        };
        match (id, args.as_slice()) {
            (id::STD_ARENA_ARENA, []) => {
                let a = self.rt(RtFn::ArenaNew, Ty::Ptr, vec![]);
                if dst.is_some() {
                    set(self, vec![a]);
                } else {
                    self.glue(&result, &[a]);
                }
            }
            (id::STD_ARENA_ALLOC, [(_, a), (_, v)]) => {
                let e = elem(self)?;
                let a = self.scalar1(a)?;
                let v = self.atom(v, &e)?;
                let words = Operand::Int(v.len() as i128);
                let drop = if Self::has_heap(&e) {
                    Operand::CFunc(self.thunk_id(Thunk::Drop, &e))
                } else {
                    Operand::Int(0)
                };
                let slot = self.rt(RtFn::ArenaAlloc, Ty::Ptr, vec![a, words, drop]);
                self.write(&At::Words(slot.clone(), 0), v);
                set(self, vec![slot]);
            }
            (id::STD_ARENA_REF_GET, [(_, r)]) => {
                let e = elem(self)?;
                let r = self.scalar1(r)?;
                let v = self.read(&At::Words(r, 0), &e);
                // Yan Core binds the view as an owned value and drops it, so it gets a copy (#2308).
                let v = self.clone_value(v, &e)?;
                if dst.is_some() {
                    set(self, v);
                } else {
                    self.glue(&e, &v);
                }
            }
            (id::STD_ARENA_REF_SET, [(_, r), (_, v)]) => {
                let e = elem(self)?;
                let r = self.scalar1(r)?;
                let v = self.atom(v, &e)?;
                let old = self.read(&At::Words(r.clone(), 0), &e);
                self.glue(&e, &old);
                self.write(&At::Words(r, 0), v);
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

#[cfg(test)]
mod tests {
    #[test]
    fn native_lowering_refuses_an_inconsistent_result_shape() {
        let (module, diagnostics) = yan_core::parse(
            "arena.yir",
            r#"module t
fn main() -> Unit {
    let value: i64 = std.arena.Arena()
    ret ()
}
"#,
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let err = crate::lower(&module.unwrap()).expect_err("inconsistent intrinsic result");
        assert!(
            err.contains("invalid result type for `std.arena.Arena`"),
            "{err}"
        );
    }
}
