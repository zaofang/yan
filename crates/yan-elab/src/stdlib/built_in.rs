//! The built-in std types a module declares a type of the name of (17.2, R1498, R1274; #4189).
//!
//! A std item's signature and fields resolve their type names in std, so a std
//! `ZonedDateTime`'s `zone` is the built-in `TimeZone` beside a module's own `class TimeZone`.
//! A built-in is no copy elaboration declares ([`super::shadow`]); Yan Core spells it by its full
//! path, `std.time.TimeZone` ([`yan_core::std_copy::built_in`]), wherever the module declares a
//! type of its name, and by its bare name everywhere else. The set is fixed once per module
//! ([`within`]) and read where a type takes its Yan Core spelling ([`crate::ty::Ty::core`]).

use std::cell::RefCell;
use std::collections::HashSet;

use yan_hir as j;

thread_local! {
    /// The built-in std types, by Yan Core name, that the module being elaborated declares a
    /// type of the name of.
    static SHADOWED: RefCell<HashSet<&'static str>> = RefCell::new(HashSet::new());
}

/// The built-in std types ([`yan_core::std_copy::BUILT_IN`]) that `m` declares a record, sum or
/// newtype of the name of, by Yan Core name.
pub(crate) fn of(m: &j::Module) -> HashSet<&'static str> {
    let own: HashSet<&str> = (m.items.iter())
        .filter(|it| match &it.kind {
            j::ItemKind::Record(_) => true,
            j::ItemKind::Type(t) => !matches!(t.rhs, j::TypeRhs::Alias(_) | j::TypeRhs::Caps(_)),
            _ => false,
        })
        .map(|it| it.kind.name())
        .collect();
    (yan_core::std_copy::BUILT_IN.iter())
        .map(|(n, _)| *n)
        .filter(|n| own.contains(n))
        .collect()
}

/// Run `f` with `shadowed` ([`of`]) as the built-in std types the module declares a type of the
/// name of. The set before is back when `f` returns or unwinds, so a nested elaboration (a
/// stage-0 run) keeps its own.
pub(crate) fn within<T>(shadowed: HashSet<&'static str>, f: impl FnOnce() -> T) -> T {
    struct Restore(HashSet<&'static str>);
    impl Drop for Restore {
        fn drop(&mut self) {
            SHADOWED.with(|s| *s.borrow_mut() = std::mem::take(&mut self.0));
        }
    }
    let _restore = Restore(SHADOWED.with(|s| std::mem::replace(&mut *s.borrow_mut(), shadowed)));
    f()
}

/// Whether the module declares a type of the name of built-in std type `name` (Yan Core name),
/// which then hides the built-in from the module's own type names (R1274).
pub(crate) fn shadowed(name: &str) -> bool {
    SHADOWED.with(|s| s.borrow().contains(name))
}

/// The Yan Core spelling of built-in std type `name` (Yan Core name): its full path
/// `std.<module>.<name>` where the module declares a type of its name ([`shadowed`]), else
/// `name`.
pub(crate) fn spelled(name: &str) -> String {
    match yan_core::std_copy::built_in_module(name).filter(|_| shadowed(name)) {
        Some(module) => yan_core::std_copy::path(module, name),
        None => name.to_owned(),
    }
}
