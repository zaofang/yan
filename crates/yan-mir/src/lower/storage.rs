//! `RawCell[T]` (6.3) and `Uninit[T]` (3.5): each is a block that holds a `T` as memory does, so its
//! address stays when the value moves and a `let` borrow of it reaches the same bytes. The checked
//! machine knows which bytes of a block were never written, so a read of an `Uninit` with no value
//! is `ub(6)`.

use super::*;

pub(super) const STORAGE_IDS: &[registry::Id] = &[
    id::STD_RAW_CELL_RAWCELL,
    id::STD_RAW_CELL_AS_PTR,
    id::STD_RAW_CELL_INTO_INNER,
    id::STD_UNINIT_UNINIT,
    id::STD_UNINIT_WRITE,
    id::STD_UNINIT_AS_PTR,
    id::STD_UNINIT_ASSUME_INIT,
];

impl<'m> Fn<'_, 'm> {
    /// A new block for an `e`.
    fn storage_block(&mut self, e: &Shape) -> R<Operand> {
        let m = self.types.layouts.mem(e);
        if m.align > 8 {
            return unsupported(
                "a `RawCell` or an `Uninit` of a type aligned to more than 8 bytes",
            );
        }
        let words = m.elem.size.div_ceil(8).max(1);
        Ok(self.rt(RtFn::AllocUninit, Ty::Ptr, vec![Operand::Int(words.into())]))
    }

    /// Where the value of the block `b` lies.
    fn storage_at(&mut self, b: &Operand, e: &Shape) -> At {
        let p = self.ptr_op(PtrOp::Root, b.clone(), None);
        At::Mem(p, self.types.layouts.mem(e).cells)
    }

    /// The value in the block `b`, which is gone.
    pub(super) fn storage_out(&mut self, b: &Operand, e: &Shape) -> Vec<Operand> {
        let at = self.storage_at(b, e);
        let v = self.read(&at, e);
        self.free(RtFn::EnvFree, b.clone());
        v
    }

    pub(super) fn storage_call(
        &mut self,
        id: registry::Id,
        c: &y::Call,
        dst: Option<Var>,
    ) -> R<()> {
        let args = Self::value_args(c)?;
        let Some(e) = self.targ(c)? else {
            return unsupported("a `RawCell` or an `Uninit` without its type");
        };
        let v = match (id, args.as_slice()) {
            (id::STD_RAW_CELL_RAWCELL, [(_, v)]) => {
                let v = self.atom(v, &e)?;
                let b = self.storage_block(&e)?;
                let at = self.storage_at(&b, &e);
                self.write(&at, v);
                vec![b]
            }
            (id::STD_UNINIT_UNINIT, []) => vec![self.storage_block(&e)?],
            (id::STD_UNINIT_WRITE, [(_, b), (_, v)]) => {
                let b = self.scalar1(b)?;
                let v = self.atom(v, &e)?;
                let at = self.storage_at(&b, &e);
                self.write(&at, v);
                return Ok(());
            }
            (id::STD_RAW_CELL_AS_PTR | id::STD_UNINIT_AS_PTR, [(_, b)]) => {
                if !self.types.layouts.mem(&e).exact {
                    return unsupported(
                        "a pointer to a type that holds an `Atomic`, a `RawCell` or an `Uninit`, \
                         or an `@layout` not laid out yet",
                    );
                }
                let b = self.scalar1(b)?;
                vec![self.ptr_op(PtrOp::Root, b, None)]
            }
            (id::STD_RAW_CELL_INTO_INNER | id::STD_UNINIT_ASSUME_INIT, [(_, b)]) => {
                let b = self.scalar1(b)?;
                self.storage_out(&b, &e)
            }
            _ => {
                return unsupported(format!(
                    "call of `{}` with these arguments",
                    c.path.join(".")
                ));
            }
        };
        match &dst {
            Some(d) => self.copy_to(&d.locals.clone(), v),
            // A result that nothing takes is dropped as its own type.
            None => {
                let s = match id {
                    id::STD_RAW_CELL_RAWCELL => Shape::Cell(Box::new(e)),
                    id::STD_UNINIT_UNINIT => Shape::Uninit(Box::new(e)),
                    _ => return Ok(()),
                };
                self.glue(&s, &v);
            }
        }
        Ok(())
    }
}
