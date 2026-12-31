//! A call of a trait's function through a bound (10.2, 17.2): in Yan Core it names the trait
//! that declares the function, `Same.same(let x, let y)`, as a call on a concrete type names the
//! type, `P.same(let p, let q)`. The trait's path keeps the call apart from a function of the
//! module with the same name, which a bare `same(let x, let y)` names (R1028, #2679). Every pass
//! that resolves a call asks [`method`] which function such a path calls, and [`receiver_at`]
//! which argument it dispatches on.

use std::collections::HashSet;

use crate::ast::{Arg, Item, ItemKind, Module, Name, Param};

/// The attribute that marks a trait item as the declaration of a std trait the elaborator wrote
/// into the module (#2770 item 4): its signatures are the std sources', so a call through a
/// bound on it is typed by them, and it is not a trait of the module's own.
pub const STD_MARK: &str = "std";

/// Whether `it` declares a std trait: a trait item the std sources declare, marked [`STD_MARK`].
pub fn is_std_declaration(it: &Item) -> bool {
    matches!(&it.kind, ItemKind::Trait(t) if std_trait(&t.path.join(".")))
        && it.attrs.iter().any(|a| a.name == STD_MARK)
}

/// The traits a call may be qualified by: each trait the module declares, by its path, each
/// trait the std sources declare (`Sched`), and each that an impl of the module names, as `Eq`,
/// which has no declaration (#4825).
pub struct Traits(HashSet<String>);

impl Traits {
    pub fn of(m: &Module) -> Self {
        Traits(
            m.items
                .iter()
                .filter_map(|it| match &it.kind {
                    ItemKind::Trait(t) => Some(t.path.join(".")),
                    ItemKind::Impl(i) if !i.fns.is_empty() => Some(i.trait_.path.join(".")),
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

    /// The declaring trait selected by a qualified call through a bound.
    pub fn qualifier<'p>(&self, path: &'p [Name]) -> Option<&'p [Name]> {
        self.method(path).map(|_| &path[..path.len() - 1])
    }

    /// Whether a call of `path` may dispatch to an impl of trait `tr`: always for a bare call,
    /// and for a call through a bound only when [`Self::qualifier`] names `tr`.
    pub fn admits(&self, path: &[Name], tr: &[Name]) -> bool {
        self.qualifier(path).is_none_or(|q| same_trait(q, tr))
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

/// Whether two paths name the same trait. A trait is identified by its dotted text, as
/// [`Traits`] keys it: the elaborator writes an impl's trait as one segment, `traits.Describe`,
/// while a call names it segment by segment, `traits.Describe.describe`.
pub fn same_trait(a: &[Name], b: &[Name]) -> bool {
    a.join(".") == b.join(".")
}

/// Internal dispatch suffix. The separator cannot occur in a source path.
pub fn method_suffix(tr: Option<&[Name]>, method: &str) -> String {
    match tr {
        Some(tr) => format!(".@{}.{method}", tr.join(".")),
        None => format!(".{method}"),
    }
}

/// The position of the argument a dispatched call picks its function by (R1343): its first value
/// argument, the receiver `x` of `x.say()`. A function's capabilities come first in Yan Core
/// (7.2), so `Say.say(cap io, let x)` dispatches on `x`, never on `io`. `None` when the call
/// has no value argument.
pub fn receiver_at(args: &[Arg]) -> Option<usize> {
    args.iter()
        .position(|a| matches!(a, Arg::Value(..) | Arg::Place(..)))
}

/// The argument at [`receiver_at`].
pub fn receiver(args: &[Arg]) -> Option<&Arg> {
    receiver_at(args).map(|i| &args[i])
}

/// The position of the receiver among a trait function's parameters, `self`: its first value
/// parameter, after the `cap` parameters of its `uses` (7.2). The parameter a call's
/// [`receiver_at`] argument binds.
pub fn receiver_param_at(params: &[Param]) -> Option<usize> {
    params.iter().position(|p| matches!(p, Param::Value { .. }))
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
    fn a_path_through_a_built_in_trait_with_a_written_impl_names_the_method() {
        let src = "module m\n\nrecord P { x: i64 }\n\nimpl Eq for P {\n    fn eq(let self: P, let other: P) -> bool {\n        ret true\n    }\n}\n";
        let (m, d) = crate::parse("m.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let ts = Traits::of(&m.expect("parses"));
        assert_eq!(ts.method(&path("Eq.eq")).map(String::as_str), Some("eq"));
        assert_eq!(ts.method(&path("Ord.cmp")), None);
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

    #[test]
    fn a_qualified_call_admits_its_trait_however_the_impl_spells_it() {
        let src = "module m\n\ntrait traits.Size {\n    fn size(let self: Self) -> i64\n}\n\n\
                   trait traits.Other {\n    fn size(let self: Self) -> i64\n}\n";
        let (m, d) = crate::parse("m.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let ts = Traits::of(&m.expect("parses"));
        let call = path("traits.Size.size");
        // The elaborator writes an impl's trait as one dotted segment.
        assert!(ts.admits(&call, &["traits.Size".into()]));
        assert!(ts.admits(&call, &path("traits.Size")));
        assert!(!ts.admits(&call, &["traits.Other".into()]));
        assert!(ts.admits(&path("size"), &["traits.Other".into()]));
    }

    #[test]
    fn a_call_dispatches_on_its_first_value_argument() {
        use crate::ast::{Atom, Conv};
        use yan_diag::Span;
        let at = Span::default();
        let val = |n: &str| Arg::Value(Conv::Let, Atom::Name(n.into(), at), at);
        let cap = |n: &str| Arg::Cap(n.into(), at);
        assert_eq!(receiver_at(&[val("x"), val("y")]), Some(0));
        assert_eq!(receiver_at(&[cap("io"), cap("fs"), val("x")]), Some(2));
        assert_eq!(receiver(&[cap("io"), val("x")]), Some(&val("x")));
        assert_eq!(receiver_at(&[cap("io")]), None);
    }
}
