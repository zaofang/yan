//! The variants the module declares. A bare name in a pattern or an atom is a variant when the
//! module's sums declare it without fields, whatever its case, so `A` of `type S = A() | B()`
//! prints as `A()`; for a name the module does not declare, raise keeps its heuristic (#2834).
//! A bare name in a pattern that names a variant with fields, which Yan Core reads as a test for
//! that variant (R1558, [`yan_core::bindings::variants`]), prints as `B()` too, the test the
//! surfaces read (N25, #4526).

use super::*;

thread_local! {
    /// The variant names without fields of the module being raised.
    static DECLARED: RefCell<HashSet<String>> = RefCell::default();
    /// The variant names with fields of the prelude and the module being raised.
    static WITH_FIELDS: RefCell<HashSet<String>> = RefCell::default();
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
                    .filter(|v| yan_core::bindings::is_unit_variant(v))
                    .map(|v| v.name.clone()),
            ),
            _ => None,
        })
        .flatten()
        .collect();
    let units = yan_core::bindings::units(&m.items);
    let mut fields = yan_core::bindings::variants(&m.items);
    fields.retain(|n| !units.contains(n));
    DECLARED.with(|d| *d.borrow_mut() = names);
    WITH_FIELDS.with(|d| *d.borrow_mut() = fields);
}

/// Whether the module being raised declares a variant without fields named `n`.
pub(super) fn declared(n: &str) -> bool {
    DECLARED.with(|d| d.borrow().contains(n))
}

/// Whether the bare name `n` in a pattern names a variant with fields, of the prelude or the
/// module being raised, and so tests for it (R1558).
pub(super) fn with_fields(n: &str) -> bool {
    WITH_FIELDS.with(|d| d.borrow().contains(n))
}
