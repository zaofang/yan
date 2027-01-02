//! Yan Core to Yan Core optimization (22.3, R771). Every pass reads and writes Yan Core; the
//! code generators lower its output through `yan-mir`.

mod budget;
mod drops;
mod enums;
mod erased;
mod failinst;
mod fuse;
mod generated;
mod handlers;
mod impls;
mod inherit;
mod joins;
mod last_use;
mod mono;
mod owned;
mod refined;
mod reuse;
mod temps;
mod unshadow;

use yan_core::ast::Module;
use yan_diag::Diagnostic;

pub use drops::elaborate as elaborate_drops;
pub use erased::{
    has_generic_asserts, has_generic_groups, has_generic_key_index, has_typed_generic_sums,
};
pub use mono::{DEPTH, monomorphize, monomorphize_with_origins};

#[derive(Debug)]
pub enum Error {
    /// What the pass cannot specialize yet.
    Unsupported(String),
    Diag(Box<Diagnostic>),
}

fn budget_error(file: &str, at: yan_diag::Span, what: &str) -> Error {
    Error::Diag(Box::new(Diagnostic::error(
        "E017",
        file,
        at,
        "",
        yan_diag::message("E017.unsupported", &[("what", what)]),
    )))
}

/// Whether `m` has an impl for an instance of a generic type (`Pair[i64]`, or `Pair[T]` of an
/// impl with parameters, RFC 0114). Its methods dispatch on type arguments, so a module that
/// has one runs monomorphized on every backend.
pub fn has_instance_impls(m: &Module) -> bool {
    use yan_core::ast::{ItemKind, Type};
    m.items.iter().any(|it| {
        matches!(&it.kind, ItemKind::Impl(i)
            if !i.tparams.is_empty() || matches!(&i.for_ty, Type::Named(n) if !n.args.is_empty()))
    })
}

/// `m` with the checks its types and traits ask for, or `None` when they ask for none: those of
/// R340 where a value enters a refined type, and a trait's contracts in each impl of it (8.5).
/// [`optimize`] makes them itself.
pub fn with_checks(m: &Module) -> Result<Option<Module>, Error> {
    let inherited = inherit::clauses(m);
    Ok(refined::checked(inherited.as_ref().unwrap_or(m))?.or(inherited))
}

/// Where `m` writes each list comprehension that is never built (R480).
pub fn fused(m: &Module) -> std::collections::HashSet<yan_diag::Span> {
    fuse::with_sites(m).1
}

/// Whether a type of `m` has its own `Drop`, whose body its drops run (5.4).
pub fn has_drop_bodies(m: &Module) -> bool {
    !yan_check::own::RunsDrop::new(m).is_empty()
}

/// The module the interpreter runs for `module`: its instances made and its drops elaborated.
/// It runs monomorphized where erased types would change a result: impls of generic types,
/// a generic sum at a float or a sized integer (#2925, #2939), a cluster group opened at a
/// type parameter, whose element type identity is the instance (R1450), an `assert` of a
/// comparison at a type parameter, whose message shows each side as its instance type says
/// (R1492), and a dict indexed at a type parameter, whose missing key is shown the same way.
pub fn interp_module(name: &str, module: &Module) -> Result<Module, Error> {
    let refined = with_checks(module)?;
    let module = refined.as_ref().unwrap_or(module);
    let fused = fuse::module(module);
    let module = fused.as_ref().unwrap_or(module);
    if has_instance_impls(module)
        || has_typed_generic_sums(module)
        || has_generic_groups(module)
        || has_generic_asserts(module)
        || has_generic_key_index(module)
    {
        monomorphize(name, module).and_then(|m| elaborate_drops(&m))
    } else {
        elaborate_drops(module)
    }
}

/// The passes native builds always run (R773): monomorphization, the instances of functions
/// called with fail-transparent closures (4.6), dict values read where they are ([`fuse::entries`]),
/// drop elaboration, then reuse analysis.
pub fn optimize(file: &str, m: &Module) -> Result<Module, Error> {
    let checked = with_checks(m)?;
    let m = checked.as_ref().unwrap_or(m);
    let fused = fuse::module(m);
    let m = fused.as_ref().unwrap_or(m);
    // The backends pass a place argument by value-result through a variable (RFC 0191).
    let (m, unlent) = yan_core::lent::unlend(m);
    if let Some(u) = unlent.first() {
        return Err(Error::Unsupported(yan_diag::message(u.what, &[])));
    }
    let m = failinst::instantiate(file, &monomorphize(file, &m)?)?;
    let m = unshadow::module(&m);
    let mut m = fuse::entries(&m).unwrap_or(m);
    last_use::module(&mut m);
    let out = reuse::module(drops::elaborate_in(file, &m)?);
    match yan_check::check_optimized(file, &out).into_iter().next() {
        None => Ok(out),
        Some(d) => Err(Error::Diag(Box::new(d))),
    }
}
