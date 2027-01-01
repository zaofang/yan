//! The sharing class of a capability (7.1, R342), as Yan Core shows it: a capability is the
//! trait type of a `cap` parameter or `with` binding, and it is exclusive exactly when the module
//! holds the declaration only a user capability has, its trait, without the mark `@shared`
//! (`@splittable` is not supported yet, E017). A built-in capability (7.1) is
//! split, shared or ambient, and a foreign library's (12.2) is shared: neither has a trait in the
//! module. The trait of a user capability that another module or package declares is copied in
//! by the package linker, under its qualified name (`counting.Counter`), wherever a function that
//! uses it is (#2371); a library's capability has no trait to copy, so it is shared wherever its
//! extern block is, also in a dependency whose ffi modules a dependent never sees (R1064).

use std::collections::HashSet;

use crate::ast::{Item, ItemKind, Type};
use crate::facts::capability_type;
use crate::trait_call::STD_MARK;

/// The built-in capabilities by their `uses` names (7.1).
pub const BUILT_IN: [&str; 22] = [
    "alloc",
    "sched",
    "rand",
    "fault",
    "io",
    "log",
    "metrics",
    "net",
    "fs",
    "tmp",
    "time",
    "env",
    "proc",
    "signals",
    "crypto_rand",
    "py",
    "toolchain",
    "nondet",
    "shield",
    "gpu",
    "critical_section",
    "cluster",
];

/// Whether `t`, a trait name, is the type of a built-in capability (7.1).
pub fn built_in_type(t: &str) -> bool {
    t == "Allocator" || BUILT_IN.iter().any(|b| capability_type(b) == t)
}

/// The capability a trait of a module's Yan Core makes exclusive, by its own name: the trait's
/// name for one the module declares, and the last segment of a copy's (`counting.Counter` is
/// `Counter`), which never takes a built-in's name, since `uses io` names std's `io` in every
/// module (7.1). A capability named like a built-in is E346 where it is declared or taken
/// (`yan_elab::cap_names`, #4663), so a module trait of a built-in's name is never a capability of
/// a program that checks. Elaboration names a copy by one dotted segment and the Yan Core reader
/// by several, so both are read.
pub fn exclusive_name(path: &[String]) -> Option<String> {
    let path = path.join(".");
    match path.rsplit_once('.') {
        None => Some(path),
        Some((_, name)) if !built_in_type(name) => Some(name.to_owned()),
        Some(_) => None,
    }
}

/// The name of a trait, without the module it is copied from.
fn last(path: &str) -> &str {
    path.rsplit_once('.').map_or(path, |(_, name)| name)
}

/// The trait among `traits` that declares the user capability of type `cap`: the one of that name,
/// or the copy of another module's whose own name it is, as [`exclusive_name`] reads them.
pub fn declared_by<'t>(
    cap: &[String],
    traits: impl IntoIterator<Item = &'t String>,
) -> Option<&'t String> {
    let cap = cap.join(".");
    let named = |t: &&String| **t == cap || last(t) == cap && !built_in_type(&cap);
    // The module's own comes before a copy.
    traits
        .into_iter()
        .filter(named)
        .min_by_key(|t| (**t != cap, *t))
}

/// The Yan Core attribute of a capability trait whose capability is shared (7.1, R342).
pub const SHARED: &str = "shared";

/// The exclusive capabilities of a module, by the traits it holds.
pub struct Sharing {
    /// The names of the capability types the module's traits make exclusive ([`exclusive_name`]);
    /// std's traits, marked `@std`, make none.
    exclusive: HashSet<String>,
    /// Those of the traits marked [`SHARED`].
    shared: HashSet<String>,
}

impl Sharing {
    pub fn of(items: &[Item]) -> Sharing {
        let (mut exclusive, mut shared) = (HashSet::new(), HashSet::new());
        for it in items {
            let marked = |mark| it.attrs.iter().any(|a| a.name == mark);
            match &it.kind {
                ItemKind::Trait(t) if marked(SHARED) => {
                    let path = t.path.join(".");
                    shared.insert(last(&path).to_owned());
                }
                ItemKind::Trait(t) if !marked(STD_MARK) => {
                    exclusive.extend(exclusive_name(&t.path))
                }
                _ => {}
            }
        }
        Sharing { exclusive, shared }
    }

    /// Whether `t` is the capability of a trait of the module marked [`SHARED`]: tasks that may run
    /// at once share its handler, which is Sync (R342).
    pub fn shared(&self, t: &Type) -> bool {
        matches!(t, Type::Named(n) if self.shared.contains(last(&n.path.join("."))))
    }

    /// Whether the capability of type `t` is exclusive (7.1, R342): its operations, and a call
    /// that passes it, are `inout` accesses of it (4.3), and it is not Sync (6.4).
    pub fn exclusive(&self, t: &Type) -> bool {
        let Type::Named(n) = t else {
            return false;
        };
        self.exclusive.contains(last(&n.path.join(".")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(s: &str) -> Type {
        Type::Named(crate::ast::Named {
            path: s.split('.').map(Into::into).collect(),
            args: Vec::new(),
        })
    }

    fn sharing(src: &str) -> Sharing {
        let (m, d) = crate::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        Sharing::of(&m.expect("parses").items)
    }

    #[test]
    fn built_in_library_and_traitless_capabilities_are_not_exclusive() {
        let s = sharing("module t\nunsafe extern \"C\" lib zlib link \"z\" {\n}\n");
        for t in [
            "Io",
            "Fs",
            "Time",
            "Nondet",
            "Shield",
            "CriticalSection",
            "Sched",
            "Allocator",
            // A library's capability, and one whose trait the module does not hold.
            "Zlib",
            "Counter",
        ] {
            assert!(!s.exclusive(&named(t)), "{t}");
        }
    }

    #[test]
    fn the_mark_makes_a_held_trait_s_capability_shared() {
        let kv = "trait Kv {\n    fn get(let self: Self) -> i64\n}\n";
        let s = sharing(&format!("module t\n@shared\n{kv}"));
        assert!(s.shared(&named("Kv")) && !s.exclusive(&named("Kv")));
        assert!(!s.shared(&named("Io")));
        // A copy of another module's trait is named with that module.
        let copy = kv.replace("Kv", "store.Kv");
        assert!(sharing(&format!("module t\n@shared\n{copy}")).shared(&named("Kv")));
    }

    #[test]
    fn a_held_trait_makes_its_capability_exclusive_and_a_copy_never_shadows_a_built_in() {
        let s = sharing(
            "module t
trait Io {
    fn poke(let self: Self) -> i64
}
trait counting.Counter {
    fn bump(let self: Self) -> i64
}
trait other.Time {
    fn tick(let self: Self) -> i64
}
",
        );
        // The module's own `Io` is the user's, not std's.
        assert!(s.exclusive(&named("Io")));
        // A copy of another module's or package's trait, by its own name.
        assert!(s.exclusive(&named("Counter")));
        // A copy named like a built-in leaves the built-in std's.
        assert!(!s.exclusive(&named("Time")));
        // Elaboration names a copy by one dotted segment.
        let one = |p: &str| exclusive_name(&[p.to_owned()]);
        assert_eq!(one("counting.Counter").as_deref(), Some("Counter"));
        assert_eq!(one("other.Io"), None);
        assert_eq!(one("Io").as_deref(), Some("Io"));
        assert!(!sharing("module t\n").exclusive(&named("Io")));
    }
}
