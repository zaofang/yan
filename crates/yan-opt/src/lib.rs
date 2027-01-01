//! Yan Core to Yan Core optimization (22.3, R771). Every pass reads and writes Yan Core; the
//! code generators lower its output through `yan-mir`.

mod budget;
mod drops;
mod enums;
mod erased;
mod failinst;
mod generated;
mod handlers;
mod impls;
mod joins;
mod mono;
mod owned;
mod refined;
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

/// `m` with the checks of R340 where a value enters a refined type, or `None` when it has no such
/// type. [`optimize`] makes them itself.
pub fn check_refined(m: &Module) -> Result<Option<Module>, Error> {
    refined::checked(m)
}

/// Whether a type of `m` has its own `Drop`, whose body its drops run (5.4).
pub fn has_drop_bodies(m: &Module) -> bool {
    !yan_check::own::RunsDrop::new(m).is_empty()
}

/// The passes native builds always run (R773): monomorphization, the instances of functions
/// called with fail-transparent closures (4.6), then drop elaboration.
pub fn optimize(file: &str, m: &Module) -> Result<Module, Error> {
    let refined = refined::checked(m)?;
    let m = refined.as_ref().unwrap_or(m);
    // The backends pass a place argument by value-result through a variable (RFC 0191).
    let (m, unlent) = yan_core::lent::unlend(m);
    if let Some(u) = unlent.first() {
        return Err(Error::Unsupported(yan_diag::message(u.what, &[])));
    }
    let m = failinst::instantiate(file, &monomorphize(file, &m)?)?;
    let out = drops::elaborate_in(file, &unshadow::module(&m))?;
    match yan_check::check_optimized(file, &out).into_iter().next() {
        None => Ok(out),
        Some(d) => Err(Error::Diag(Box::new(d))),
    }
}
