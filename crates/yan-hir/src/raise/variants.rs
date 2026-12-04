//! The nullary variants the module declares. A bare name in a pattern or an atom is a variant
//! when the module's sums declare it, whatever its case, so `A` of `type S = A() | B()` prints as
//! `A()`; for a name the module does not declare, raise keeps its heuristic (#2834).

use super::*;

thread_local! {
    /// The variant names of the module being raised.
    static DECLARED: RefCell<HashSet<String>> = RefCell::default();
}

/// Records the variants of the sums `m` declares, before its items are raised.
pub(super) fn declare(m: &y::Module) {
    let names = m
        .items
        .iter()
        .filter_map(|it| match &it.kind {
            y::ItemKind::Sum(s) => Some(
                s.variants
                    .iter()
                    .filter(|v| v.fields.as_ref().is_none_or(Vec::is_empty))
                    .map(|v| v.name.clone()),
            ),
            _ => None,
        })
        .flatten()
        .collect();
    DECLARED.with(|d| *d.borrow_mut() = names);
}

/// Whether the module being raised declares a variant named `n`.
pub(super) fn declared(n: &str) -> bool {
    DECLARED.with(|d| d.borrow().contains(n))
}
