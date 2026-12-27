//! The std traits a type takes with `@derive` (10.4), the supertraits of the std traits (R1217)
//! and the std traits known by name alone: one table, which elaboration checks a derive and a
//! bound against, raise reads to recover a derive that leaves no impl in Yan Core, and the Yan
//! Core checker reads to tell a bound that names a trait from one that names none (#2140 item 11).

/// The std traits with a `derived` body (10.4); `From` derives on sums (R432).
pub const DERIVABLE: [&str; 10] = [
    "Eq", "Ord", "TotalOrd", "Hash", "Show", "Default", "Wire", "Num", "From", "Cli",
];

/// The derives whose fields must implement the trait too (E282).
pub const FIELD_TRAITS: [&str; 6] = ["Eq", "Ord", "TotalOrd", "Hash", "Show", "Wire"];

/// The supertraits of the std traits, which have no declaration (R1217).
pub const STD_SUPERS: [(&str, &[&str]); 1] = [("Ord", &["Eq"])];

/// The std traits an impl implements that no std source declares, besides the `unsafe` ones
/// (R1288) and the derivable ones, with the number of their parameters: `Index[K]` (RFC 0115
/// D4) and `Drop` (R343). `Exit` (R430) is declared in `std.result` (#2691 item 2).
pub const STD_IMPLS: [(&str, usize); 2] = [("Index", 1), ("Drop", 0)];

/// The std traits declared `unsafe trait` (10.2, R1288).
pub const STD_UNSAFE: [&str; 3] = ["Allocator", "Send", "Sync"];

/// The supertraits of std trait `tr`, empty for a trait with none.
pub fn std_supers(tr: &str) -> &'static [&'static str] {
    STD_SUPERS
        .iter()
        .find(|(t, _)| *t == tr)
        .map_or(&[], |(_, s)| s)
}

/// Whether `tr` is a std trait that a bound, a supertrait or an impl header may name without a
/// declaration in the module (10.1, 10.2, #2140 items 9, 11 and 13): a derivable one, one the
/// std sources declare (`Sched`, `Concurrent`), or one known by name alone (`Drop`, `Send`).
pub fn known_std(tr: &str) -> bool {
    DERIVABLE.contains(&tr)
        || crate::trait_call::std_trait(tr)
        || STD_IMPLS.iter().any(|(t, _)| *t == tr)
        || STD_UNSAFE.contains(&tr)
}

/// The number of parameters of `tr`, a std trait [`known_std`] accepts that is not derivable:
/// those of [`STD_IMPLS`], none otherwise (no trait of the std sources, nor `Send` or `Sync`,
/// has any).
pub fn std_params(tr: &str) -> usize {
    STD_IMPLS
        .iter()
        .find(|(t, _)| *t == tr)
        .map_or(0, |(_, n)| *n)
}
