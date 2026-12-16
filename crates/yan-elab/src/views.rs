//! Which declared types hold a view (4.5): "any type that contains a view (tuple, `Option`,
//! `List`, sum, record, closure, iterator adapter) is second-class and carries the view's
//! sources". Read from the written types, so a holder is known before its fields are typed.

use std::collections::{HashMap, HashSet};

use yan_hir as j;

use crate::ty::Ty;

/// The records and sums that hold a view, those that hold a closure, and the fields of each
/// constructor that hold either.
#[derive(Default)]
pub(crate) struct Holders {
    pub types: HashSet<String>,
    pub ctors: HashMap<String, Vec<String>>,
    /// The records and sums the module declares: a declared `Ref` hides the arena reference
    /// (17.2), as type resolution has it, so it is an ordinary record (RFC 0173 D3).
    declared: HashSet<String>,
    /// The records and sums with a field that holds a closure, which may hold a view.
    pub fns: HashSet<String>,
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

    /// Whether a value of written type `t` holds a closure: one itself, an iterator (R1335), or a
    /// container, tuple, record or sum that holds one.
    fn holds_fn(&self, t: &j::Type) -> bool {
        match t {
            j::Type::Callable { .. } => true,
            j::Type::Named { path, args } => {
                path == &["Iter"]
                    || path.last().is_some_and(|n| self.fns.contains(n))
                    || args
                        .iter()
                        .any(|a| matches!(a, j::TArg::Type(t) if self.holds_fn(t)))
            }
            _ => false,
        }
    }

    /// Adds the records, sums and aliases of `items` that hold a view or a closure, through each
    /// other in any order.
    pub fn collect(&mut self, items: &[j::Item]) {
        let mut ctors: Vec<(&str, &str, &[j::Field])> = Vec::new();
        let mut aliases: Vec<(&str, &[j::Type])> = Vec::new();
        for it in items {
            match &it.kind {
                j::ItemKind::Record(r) => {
                    self.declared.insert(r.name.clone());
                    ctors.push((&r.name, &r.name, &r.fields));
                }
                j::ItemKind::Type(td) => match &td.rhs {
                    j::TypeRhs::Sum(vs) => {
                        self.declared.insert(td.name.clone());
                        ctors.extend(vs.iter().map(|v| (&*td.name, &*v.name, &*v.fields)));
                    }
                    // An alias holds what the type it names does (#3265).
                    j::TypeRhs::Alias(ts) => aliases.push((&td.name, ts)),
                    _ => {}
                },
                _ => {}
            }
        }
        loop {
            let before = self.types.len() + self.fns.len();
            for (name, ts) in &aliases {
                if ts.iter().any(|t| self.holds(t)) {
                    self.types.insert((*name).to_owned());
                }
                if ts.iter().any(|t| self.holds_fn(t)) {
                    self.fns.insert((*name).to_owned());
                }
            }
            for (ty, ctor, fields) in &ctors {
                if fields.iter().any(|f| self.holds(&f.ty)) {
                    self.types.insert((*ty).to_owned());
                }
                if fields.iter().any(|f| self.holds_fn(&f.ty)) {
                    self.fns.insert((*ty).to_owned());
                }
                // A closure field lends what the closure captured, as a view field lends its
                // sources, but does not make the record second-class by its type.
                let held: Vec<String> = fields
                    .iter()
                    .filter(|f| self.holds(&f.ty) || self.holds_fn(&f.ty))
                    .map(|f| f.name.clone())
                    .collect();
                if !held.is_empty() {
                    self.ctors.insert((*ctor).to_owned(), held);
                }
            }
            if self.types.len() + self.fns.len() == before {
                return;
            }
        }
    }
}
