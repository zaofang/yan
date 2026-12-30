//! The sharing class of a capability (7.1, R342), as Yan Core shows it: a capability is the
//! trait type of a `cap` parameter or `with` binding, so its class is read at that position, by
//! what the type names, and never from a declaration a module may not hold. A built-in
//! capability (7.1) is split, shared or ambient, and a foreign library's (12.2) is shared; every
//! other one is a user capability, which is exclusive, since `@splittable` and `@shared` are not
//! supported yet (E017). That covers a user capability whose trait the module declares, and one
//! whose trait another module or package declares, which the module names only by its type: the
//! package linker copies the functions that use it, never the trait (#2371). The class does not
//! depend on what declares the trait, so a plain trait that no `cap` names is not a capability.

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

/// What a module says about the capabilities its `cap` types name.
pub struct Sharing {
    /// The traits the module declares itself, which no `@std` mark makes std's: a capability of
    /// one of these names is the user's, even where a built-in has the name (`trait Io`).
    own: HashSet<String>,
    /// The capability types of the module's extern blocks' libraries (12.2).
    libs: HashSet<String>,
}

impl Sharing {
    pub fn of(items: &[Item]) -> Sharing {
        let mut own = HashSet::new();
        let mut libs = HashSet::new();
        for it in items {
            match &it.kind {
                ItemKind::Trait(t) if !it.attrs.iter().any(|a| a.name == STD_MARK) => {
                    own.insert(t.path.join("."));
                }
                ItemKind::Extern(x) => {
                    libs.insert(capability_type(&x.lib));
                }
                _ => {}
            }
        }
        Sharing { own, libs }
    }

    /// Whether the capability of type `t` is exclusive (7.1, R342): its operations, and a call
    /// that passes it, are `inout` accesses of it (4.3), and it is not Sync (6.4).
    pub fn exclusive(&self, t: &Type) -> bool {
        let Type::Named(n) = t else {
            return false;
        };
        let name = n.path.join(".");
        if self.own.contains(&name) {
            return true;
        }
        let built_in = name == "Allocator" || BUILT_IN.iter().any(|b| capability_type(b) == name);
        !built_in && !self.libs.contains(&name)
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
    fn built_in_and_library_capabilities_are_not_exclusive() {
        let s = sharing("module t\nunsafe extern \"C\" lib zlib link \"z\" {\n}\n");
        for t in [
            "Io",
            "Fs",
            "Time",
            "Nondet",
            "Shield",
            "CriticalSection",
            "Sched",
            "Zlib",
        ] {
            assert!(!s.exclusive(&named(t)), "{t}");
        }
    }

    #[test]
    fn a_user_capability_is_exclusive_wherever_its_trait_is_declared() {
        let s = sharing("module t\ntrait Io {\n    fn poke(let self: Self) -> i64\n}\n");
        // The module's own `Io` is the user's, not std's.
        assert!(s.exclusive(&named("Io")));
        // A trait of another module or package, which this module does not declare.
        assert!(s.exclusive(&named("Counter")));
        assert!(!sharing("module t\n").exclusive(&named("Io")));
    }
}
