//! The std traits a type takes with `@derive` (10.4) and the supertraits of the std traits
//! (R1217): one table, which elaboration checks a derive against and raise reads to recover a
//! derive that leaves no impl in Yan Core.

/// The std traits with a `derived` body (10.4); `From` derives on sums (R432).
pub const DERIVABLE: [&str; 10] = [
    "Eq", "Ord", "TotalOrd", "Hash", "Show", "Default", "Wire", "Num", "From", "Cli",
];

/// The derives whose fields must implement the trait too (E282).
pub const FIELD_TRAITS: [&str; 6] = ["Eq", "Ord", "TotalOrd", "Hash", "Show", "Wire"];

/// The supertraits of the std traits, which have no declaration (R1217).
pub const STD_SUPERS: [(&str, &[&str]); 1] = [("Ord", &["Eq"])];

/// The supertraits of std trait `tr`, empty for a trait with none.
pub fn std_supers(tr: &str) -> &'static [&'static str] {
    STD_SUPERS
        .iter()
        .find(|(t, _)| *t == tr)
        .map_or(&[], |(_, s)| s)
}
