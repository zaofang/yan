//! The types two operands of Yan Core must have (RFC 0230): an `if` or `comptime if`
//! condition is a `bool` (D1), and an index into a `List`, `View`, `MutView`, `Deque` or
//! `Array` is an `i64` (D3), as is one into a `Bytes` or `ByteArray` (RFC 0231 D2). Each goes
//! through the one comparison a binding's value meets (`Cx::compatible`), so an operand of
//! unknown type fits (R901) and a refinement erases at the top (R1264): E201 at the operand
//! otherwise. An index into a value whose type the module can name, as a `match` pattern is
//! checked against (R1558), and that Yan Core does not index, a `Str`, a scalar, a tuple, a
//! record, a sum, a `Map` or a `Set`, is E201 at the index too (RFC 0231 D3).

use yan_core::ast::{Atom, Named, Place, Proj, Type};
use yan_core::lent::{elem_ty, entry_ty, place_ty};
use yan_core::type_text;

use crate::Cx;

/// The named type `name` with no arguments.
pub(crate) fn scalar(name: &str) -> Type {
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
    /// projection indexes a type Yan Core indexes (`elem_ty`), and E201 at it where the type is
    /// one the module can name and Yan Core does not index (RFC 0231 D3). `got` is the index's
    /// type text, as `atom` reads it.
    ///
    /// The key of `m[key k]` has the map's key type, and `m` is a map (RFC 0280).
    pub(crate) fn operand_fits(&mut self, p: &Place, k: usize, got: Option<String>) {
        let Some((pr, at)) = p.projs.get(k).and_then(|pr| Some((pr, pr.operand()?))) else {
            return;
        };
        let Some(root) = self.root_ty(&p.root) else {
            return;
        };
        let Some(mut t) = place_ty(self.g.ast, &root, &p.projs[..k]) else {
            return;
        };
        while let Type::Refined { ty, .. } = t {
            t = *ty;
        }
        let want = match (pr, &t) {
            (Proj::Index(_), Type::Named(n)) => elem_ty(n).map(|_| scalar("i64")),
            (Proj::Entry(..), Type::Named(n)) => entry_ty(n).map(|(k, _)| k.clone()),
            _ => None,
        };
        if let Some(want) = want {
            self.compatible(&want, got, at.span());
        } else if self.named_values(&t) {
            let key = match pr {
                Proj::Entry(..) => "E201.not_keyed",
                _ => "E201.not_indexed",
            };
            let t = type_text(&t).to_string();
            self.err("E201", at.span(), yan_diag::message(key, &[("t", &t)]));
        }
    }
}
