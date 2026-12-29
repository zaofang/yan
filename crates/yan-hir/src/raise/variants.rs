//! The variants the module declares, and what a bare name resolves to. A bare name in a pattern
//! or an atom is a variant when the module's sums declare it without fields, whatever its case,
//! so `A` of `type S = A() | B()` prints as `A()` (#2834). A bare name in a pattern that names a
//! variant with fields, which Yan Core reads as a test for that variant (R1558,
//! [`yan_core::bindings::variants`]), prints as `B()` too, the test the surfaces read (N25,
//! #4526). Any other name is no variant, whatever its spelling: `Rd` binds in `case Some(Rd)`.
//!
//! A bare name used as a value names the binding of that name in scope before a module item
//! (3.5), and a function or constant of the module before a variant, as the checker's lookup
//! (`module_name`) reads it; so it prints as `A()` only where it resolves to the variant (#4513).
//! The bindings are the function's parameters and the binders Yan Core reads in its body
//! ([`yan_core::bindings::core_binders`]). Elaboration gives every binder spelled like a variant
//! but a parameter another name (#4492), so in its output only a parameter hides a variant, and
//! it does so in the whole body. Hand-written Yan Core may bind a variant's name in a `let`,
//! which hides the variant only in the `let`'s scope; raise does not scope a body's names, so it
//! refuses such a binder rather than guess which uses are the local.

use super::*;

thread_local! {
    /// The variant names without fields of the module being raised.
    static DECLARED: RefCell<HashSet<String>> = RefCell::default();
    /// The variant names with fields of the prelude and the module being raised.
    static WITH_FIELDS: RefCell<HashSet<String>> = RefCell::default();
    /// The functions and constants of the module being raised, which a bare name used as a
    /// value names before a variant of the same name.
    static VALUES: RefCell<HashSet<String>> = RefCell::default();
    /// The binders of each body of the module being raised that are spelled like one of its
    /// variants without fields, by the function it is the body of.
    static HIDING: RefCell<HashMap<*const y::FnDef, Vec<String>>> = RefCell::default();
    /// The names that hide a variant in the function being raised: its parameters and the
    /// binders of its body ([`enter`]).
    static BOUND: RefCell<HashSet<String>> = RefCell::default();
}

/// Records the variants of the sums `m` declares, before its items are raised.
pub(super) fn declare(m: &y::Module) {
    let names: HashSet<String> = m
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
    let values = (m.items.iter())
        .filter_map(|it| match &it.kind {
            y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => Some(f.path.join(".")),
            y::ItemKind::Const(c) => Some(c.path.join(".")),
            _ => None,
        })
        .collect();
    let mut hiding = HashMap::new();
    for f in bodies(m) {
        let Some(body) = &f.body else { continue };
        let found = yan_core::bindings::core_binders(m, &f.params, body);
        let found: Vec<String> = found.into_iter().filter(|n| names.contains(n)).collect();
        hiding.insert(std::ptr::from_ref(f), found);
    }
    DECLARED.with(|d| *d.borrow_mut() = names);
    WITH_FIELDS.with(|d| *d.borrow_mut() = fields);
    VALUES.with(|d| *d.borrow_mut() = values);
    HIDING.with(|d| *d.borrow_mut() = hiding);
}

/// The functions of `m` with a body or a signature: its functions and generators, instances,
/// trait signatures and derived methods, and impl methods.
fn bodies(m: &y::Module) -> Vec<&y::FnDef> {
    let mut out = Vec::new();
    for it in &m.items {
        match &it.kind {
            y::ItemKind::Fn(f)
            | y::ItemKind::Gen(f)
            | y::ItemKind::Inst(y::Inst { def: f, .. }) => out.push(f),
            y::ItemKind::Trait(t) => out.extend(t.sigs.iter().chain(t.derived.iter().flatten())),
            y::ItemKind::Impl(i) => out.extend(&i.fns),
            _ => {}
        }
    }
    out
}

/// Records the names that hide a variant in `f`, before its contracts and body are raised: its
/// parameters, and its body's binders. Refuses a body that binds a variant's name other than as
/// a parameter, which only hand-written Yan Core does and whose scope raise does not follow.
pub(super) fn enter(f: &y::FnDef) -> R<()> {
    let found = HIDING.with(|h| h.borrow().get(&std::ptr::from_ref(f)).cloned());
    let found = match (found, &f.body) {
        (Some(found), _) => found,
        (None, None) => Vec::new(),
        (None, Some(_)) => return no("a function raise did not declare"),
    };
    if let Some(n) = found.first() {
        return no(format!(
            "a local `{n}` spelled like a variant, which elaboration names otherwise (#4492)"
        ));
    }
    let bound = (f.params.iter())
        .map(|p| match p {
            y::Param::Value { name, .. } | y::Param::Cap { name, .. } => name.clone(),
        })
        .collect();
    BOUND.with(|b| *b.borrow_mut() = bound);
    Ok(())
}

/// Whether the module being raised declares a variant without fields named `n`.
pub(super) fn declared(n: &str) -> bool {
    DECLARED.with(|d| d.borrow().contains(n))
}

/// Whether the bare name `n`, used as a value in the function being raised, resolves to a
/// variant without fields of the module: no binding of the function and no function or constant
/// of the module has that name (3.5).
pub(super) fn unit(n: &str) -> bool {
    declared(n)
        && !BOUND.with(|b| b.borrow().contains(n))
        && !VALUES.with(|v| v.borrow().contains(n))
}

/// Whether the bare name `n` in a pattern names a variant with fields, of the prelude or the
/// module being raised, and so tests for it (R1558).
pub(super) fn with_fields(n: &str) -> bool {
    WITH_FIELDS.with(|d| d.borrow().contains(n))
}
