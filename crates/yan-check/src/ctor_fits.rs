//! The type of a constructor, and whether each of its parts fits the type it is declared at: a
//! record's or variant's field at its declared type, at the type arguments the constructor
//! writes, else those of the type it is bound or assigned at, and a tuple's element at its
//! element type. Each part
//! goes through the one comparison a binding's value goes through, `Cx::fits`, and a function
//! value through `fn_fits` (R815, R1506): E201 at the part that does not fit (#4401).

use super::{Cx, default_policy};
use yan_core::ast::{Atom, Ctor, Named, Path, TArg, Type};
use yan_core::{subst, type_text};

impl Cx<'_, '_> {
    /// The type text of a record or variant constructor of `path` bound or assigned at `ty`,
    /// where it is known. A record or sum is nominal (3.5), so the type is the one the
    /// constructor names, at the type arguments it writes, which are invariant (R1265). A
    /// generic one written without them takes them from `ty` where `ty` names its type (R476),
    /// and is its type at its own parameters where `ty` names another (#4406).
    pub(super) fn ctor_ty(&self, path: &Path, targs: &[TArg], ty: Option<&Type>) -> Option<String> {
        let name = path.join(".");
        let (own, tparams) = match self.g.records.get(&name) {
            Some(r) => (name, r.tparams.as_slice()),
            None => {
                let sum = self.g.variant_of.get(&name)?;
                let tparams = self.g.sum_defs.get(sum).map(|d| d.tparams.as_slice());
                (sum.clone(), tparams.unwrap_or_default())
            }
        };
        let at = |args: Vec<TArg>| {
            let path = own.split('.').map(Into::into).collect();
            type_text(&Type::Named(Named { path, args })).to_string()
        };
        if !targs.is_empty() {
            return Some(at(targs.to_vec()));
        }
        if tparams.is_empty() {
            return Some(own);
        }
        // `ty` below its refinements (R1264), read at the impl's `Self`.
        let mut ty = ty?;
        while let Type::Refined { ty: base, .. } = ty {
            ty = base;
        }
        let mut read = ty.clone();
        subst::ty(&mut read, &self.g.methods.self_env(&self.key), &mut |_| {});
        match read {
            Type::Named(n) if n.path.join(".") == own => Some(type_text(ty).to_string()),
            Type::Named(_) => Some(at((tparams.iter())
                .map(|p| {
                    TArg::Type(Type::Named(Named {
                        path: vec![p.name.clone()],
                        args: Vec::new(),
                    }))
                })
                .collect())),
            _ => None,
        }
    }

    /// E201 at each field or element of `ctor`, bound or assigned at `decl`, whose value does
    /// not fit its declared type; true where the parts stand for the whole, a tuple at a tuple
    /// type of its arity. A constructor of another type than `decl`, a generic one whose type
    /// arguments `decl` does not give, and a tuple of another arity are compared whole and not
    /// here; a part whose type is unknown is never a mismatch (R901).
    pub(super) fn ctor_parts(&mut self, decl: &Type, ctor: &Ctor) -> bool {
        let mut decl = decl.clone();
        subst::ty(&mut decl, &self.g.methods.self_env(&self.key), &mut |_| {});
        // A refinement erases at the top (R1264).
        while let Type::Refined { ty, .. } = decl {
            decl = *ty;
        }
        let parts: Vec<(Type, &Atom)> = match (ctor, &decl) {
            (Ctor::Tuple(xs), Type::Tuple(ts)) if xs.len() == ts.len() => {
                let parts: Vec<(Type, &Atom)> = ts.iter().cloned().zip(xs).collect();
                self.parts_fit(parts);
                return true;
            }
            (
                Ctor::Named {
                    path,
                    targs,
                    fields,
                },
                Type::Named(n),
            ) => {
                let name = path.join(".");
                let ty = n.path.join(".");
                let v = path.last().expect("paths are non-empty");
                let names_decl = match self.g.records.contains_key(&name) {
                    true => name == ty,
                    false => self.g.variant_fields.contains_key(&(ty, v.clone())),
                };
                // Written type arguments are the constructor's own; `compatible` compares
                // them with `decl`'s whole.
                let at = match targs.is_empty() {
                    true => n.clone(),
                    false => Named {
                        path: n.path.clone(),
                        args: targs.clone(),
                    },
                };
                let tys = match names_decl {
                    true => self.ctor_field_tys(path, Some(&at)),
                    false => None,
                };
                let Some(tys) = tys else { return false };
                (fields.iter())
                    .filter_map(|(f, a)| {
                        let field = tys.iter().find(|x| x.name == *f)?;
                        Some((field.ty.clone(), a))
                    })
                    .collect()
            }
            _ => return false,
        };
        self.parts_fit(parts);
        false
    }

    /// E201 at each part whose value does not fit the type it is declared at.
    fn parts_fit(&mut self, parts: Vec<(Type, &Atom)>) {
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
