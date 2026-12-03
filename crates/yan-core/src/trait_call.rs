//! A call of a trait's function through a bound (10.2, 17.2): in Yan Core it names the trait
//! that declares the function, `Same.same(let x, let y)`, as a call on a concrete type names the
//! type, `P.same(let p, let q)`. The trait's path keeps the call apart from a function of the
//! module with the same name, which a bare `same(let x, let y)` names (R1028, #2679). Every pass
//! that resolves a call asks [`method`] which function such a path calls.

use std::collections::HashSet;

use crate::ast::{ItemKind, Module, Name};

/// The traits a call may be qualified by: each trait the module declares, by its path, and
/// each trait the std sources declare (`Sched`).
pub struct Traits(HashSet<String>);

impl Traits {
    pub fn of(m: &Module) -> Self {
        Traits(
            m.items
                .iter()
                .filter_map(|it| match &it.kind {
                    ItemKind::Trait(t) => Some(t.path.join(".")),
                    _ => None,
                })
                .collect(),
        )
    }

    /// Whether `tr` names a trait of the module or of the std sources.
    pub fn contains(&self, tr: &str) -> bool {
        self.0.contains(tr) || std_trait(tr)
    }

    /// The function a call of `path` calls through a trait: `same` for `Same.same`, dispatched
    /// on the type of the call's first argument. `None` when `path` is not a trait's path
    /// followed by a name.
    pub fn method<'p>(&self, path: &'p [Name]) -> Option<&'p Name> {
        let (m, tr) = path.split_last()?;
        (!tr.is_empty() && self.contains(&tr.join("."))).then_some(m)
    }

    /// The name a call of `path` dispatches on the type of its first argument by, where it does:
    /// a bare name (`same`, which may also name a function of the module), or a name through a
    /// trait ([`Self::method`]).
    pub fn dispatched<'p>(&self, path: &'p [Name]) -> Option<&'p Name> {
        match path {
            [m] => Some(m),
            _ => self.method(path),
        }
    }
}

/// Whether `tr` is a trait the std sources declare (`Sched`, `Concurrent`).
pub fn std_trait(tr: &str) -> bool {
    yan_std::registry::is_trait(tr)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn path(p: &str) -> Vec<Name> {
        p.split('.').map(str::to_owned).collect()
    }

    #[test]
    fn a_path_through_a_trait_names_the_method() {
        let src =
            "module m\n\ntrait Same {\n    fn same(let self: Self, let other: Self) -> bool\n}\n";
        let (m, d) = crate::parse("m.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let ts = Traits::of(&m.expect("parses"));
        let name = |p: &str| ts.method(&path(p)).cloned();
        assert_eq!(name("Same.same").as_deref(), Some("same"));
        assert_eq!(name("Sched.width").as_deref(), Some("width"));
        // A bare name, a type's method and a std function are not calls through a trait.
        for p in ["same", "P.same", "std.list.len", "Nope.same"] {
            assert_eq!(name(p), None, "{p}");
        }
    }
}
