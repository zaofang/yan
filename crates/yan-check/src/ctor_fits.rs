//! Whether each part of a constructor fits the type it is declared at: a record's or variant's
//! field at its declared type, at the type arguments of the type the constructor is bound or
//! assigned at, and a tuple's element at its element type. Each part goes through the one
//! comparison a binding's value goes through, `Cx::fits`, and a function value through
//! `fn_fits` (R815, R1506): E201 at the part that does not fit (#4401).

use super::{Cx, default_policy};
use yan_core::ast::{Atom, Ctor, Type};
use yan_core::subst;

impl Cx<'_, '_> {
    /// E201 at each field or element of `ctor`, bound or assigned at `decl`, whose value does
    /// not fit its declared type. A constructor of another type than `decl`, a generic one
    /// whose type arguments `decl` does not give, and a tuple of another arity are compared
    /// whole and not here; a part whose type is unknown is never a mismatch (R901).
    pub(super) fn ctor_parts(&mut self, decl: &Type, ctor: &Ctor) {
        let mut decl = decl.clone();
        subst::ty(&mut decl, &self.g.methods.self_env(&self.key), &mut |_| {});
        // A refinement erases at the top (R1264).
        while let Type::Refined { ty, .. } = decl {
            decl = *ty;
        }
        let parts: Vec<(Type, &Atom)> = match (ctor, &decl) {
            (Ctor::Tuple(xs), Type::Tuple(ts)) if xs.len() == ts.len() => {
                ts.iter().cloned().zip(xs).collect()
            }
            (Ctor::Named { path, fields, .. }, Type::Named(n)) => {
                let name = path.join(".");
                let ty = n.path.join(".");
                let v = path.last().expect("paths are non-empty");
                let names_decl = match self.g.records.contains_key(&name) {
                    true => name == ty,
                    false => self.g.variant_fields.contains_key(&(ty, v.clone())),
                };
                let tys = match names_decl {
                    true => self.ctor_field_tys(path, Some(n)),
                    false => None,
                };
                let Some(tys) = tys else { return };
                (fields.iter())
                    .filter_map(|(f, a)| {
                        let field = tys.iter().find(|x| x.name == *f)?;
                        Some((field.ty.clone(), a))
                    })
                    .collect()
            }
            _ => return,
        };
        for (mut want, a) in parts {
            default_policy(&mut want);
            if let (Type::Fn(_), Atom::Name(n, sp)) = (&want, a)
                && let Some(got) = self.named_value_ty(n)
            {
                self.fn_value_fits(&want, &got, n, *sp, (&[], false));
                continue;
            }
            let got = self.atom_text(a);
            self.compatible(&want, got, a.span());
        }
    }
}
