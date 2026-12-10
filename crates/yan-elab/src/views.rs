//! Which declared types hold a view (4.5): "any type that contains a view (tuple, `Option`,
//! `List`, sum, record, closure, iterator adapter) is second-class and carries the view's
//! sources". Read from the written types, so a holder is known before its fields are typed.

use std::collections::{HashMap, HashSet};

use yan_hir as j;

use crate::ty::Ty;

/// The records and sums that hold a view, and the fields of each constructor that do.
#[derive(Default)]
pub(crate) struct Holders {
    pub types: HashSet<String>,
    pub ctors: HashMap<String, Vec<String>>,
    /// The records and sums the module declares: a declared `Ref` hides the arena reference
    /// (17.2), as type resolution has it, so it is an ordinary record (RFC 0173 D3).
    declared: HashSet<String>,
}

impl Holders {
    /// Whether a value of written type `t` holds a view or `Ref`.
    pub fn holds(&self, t: &j::Type) -> bool {
        match t {
            j::Type::Named { path, args } => {
                let last = path.last().map(String::as_str);
                matches!(last, Some("View" | "MutView" | "StrView"))
                    || last.is_some_and(|n| n == "Ref" && !self.declared.contains(n))
                    || last.is_some_and(|n| self.types.contains(n))
                    || args
                        .iter()
                        .any(|a| matches!(a, j::TArg::Type(t) if self.holds(t)))
            }
            _ => false,
        }
    }

    /// Whether a value of type `t` holds a view or `Ref`: one itself, or a container, tuple,
    /// record or sum that holds one (the typed form of [`Holders::holds`]).
    pub fn holds_ty(&self, t: &Ty) -> bool {
        match t {
            Ty::View(_) | Ty::MutView(_) | Ty::StrView | Ty::Coll("Ref", _) => true,
            Ty::List(e) | Ty::Set(e) | Ty::Option(e) => self.holds_ty(e),
            Ty::Dict(k, v) | Ty::Result(k, v) => self.holds_ty(k) || self.holds_ty(v),
            Ty::Tuple(ts) | Ty::Union(ts) | Ty::Coll(_, ts) => ts.iter().any(|t| self.holds_ty(t)),
            Ty::Data(n) => self.types.contains(n),
            Ty::Inst(n, ts) => self.types.contains(n) || ts.iter().any(|t| self.holds_ty(t)),
            _ => false,
        }
    }

    /// Whether written type `t` is itself a view, or an `Option` of one: a list or `str` bound
    /// to it is viewed, not held.
    pub fn is_view(t: &j::Type) -> bool {
        let j::Type::Named { path, args } = t else {
            return false;
        };
        match path.last().map(String::as_str) {
            Some("View" | "MutView" | "StrView") => true,
            Some("Option") => args
                .iter()
                .any(|a| matches!(a, j::TArg::Type(t) if Self::is_view(t))),
            _ => false,
        }
    }

    /// Adds the records and sums of `items` that hold a view, through each other in any order.
    pub fn collect(&mut self, items: &[j::Item]) {
        let mut ctors: Vec<(&str, &str, &[j::Field])> = Vec::new();
        for it in items {
            match &it.kind {
                j::ItemKind::Record(r) => {
                    self.declared.insert(r.name.clone());
                    ctors.push((&r.name, &r.name, &r.fields));
                }
                j::ItemKind::Type(td) => {
                    if let j::TypeRhs::Sum(vs) = &td.rhs {
                        self.declared.insert(td.name.clone());
                        ctors.extend(vs.iter().map(|v| (&*td.name, &*v.name, &*v.fields)));
                    }
                }
                _ => {}
            }
        }
        loop {
            let before = self.types.len();
            for (ty, ctor, fields) in &ctors {
                let held: Vec<String> = fields
                    .iter()
                    .filter(|f| self.holds(&f.ty))
                    .map(|f| f.name.clone())
                    .collect();
                if !held.is_empty() {
                    self.types.insert((*ty).to_owned());
                    self.ctors.insert((*ctor).to_owned(), held);
                }
            }
            if self.types.len() == before {
                return;
            }
        }
    }
}
