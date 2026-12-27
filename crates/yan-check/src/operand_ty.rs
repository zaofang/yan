//! The types two operands of Yan Core must have (RFC 0230): an `if` or `comptime if`
//! condition is a `bool` (D1), and an index into a `List`, `View`, `MutView`, `Deque` or
//! `Array` is an `i64` (D3). Each goes through the one comparison a binding's value meets
//! (`Cx::compatible`), so an operand of unknown type fits (R901) and a refinement erases at the
//! top (R1264): E201 at the operand otherwise.

use yan_core::ast::{Atom, Named, Place, Proj, Type};
use yan_core::lent::{elem_ty, place_ty};

use crate::Cx;

/// The named type `name` with no arguments.
fn scalar(name: &str) -> Type {
    Type::Named(Named {
        path: vec![name.into()],
        args: Vec::new(),
    })
}

impl Cx<'_, '_> {
    /// E201 at `cond` unless it is a `bool` (D1). `got` is its type text, as `atom` reads it.
    pub(crate) fn cond_is_bool(&mut self, cond: &Atom, got: Option<String>) {
        self.compatible(&scalar("bool"), got, cond.span());
    }

    /// E201 at the index of the `k`th projection of `p` unless it is an `i64`, where that
    /// projection indexes a `List`, `View`, `MutView`, `Deque` or `Array` (D3). `got` is the
    /// index's type text, as `atom` reads it.
    pub(crate) fn index_is_int(&mut self, p: &Place, k: usize, got: Option<String>) {
        let Some(Proj::Index(at)) = p.projs.get(k) else {
            return;
        };
        let Some(root) = self.env.get(&p.root).and_then(|b| b.ty.clone()) else {
            return;
        };
        let Some(mut t) = place_ty(self.g.ast, &root, &p.projs[..k]) else {
            return;
        };
        while let Type::Refined { ty, .. } = t {
            t = *ty;
        }
        if matches!(&t, Type::Named(n) if elem_ty(n).is_some()) {
            self.compatible(&scalar("i64"), got, at.span());
        }
    }
}
