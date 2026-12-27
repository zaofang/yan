//! Where an impl may be written (10.2 coherence): `impl Trait for Type` belongs in the module that
//! declares `Trait` or the one that declares the head type constructor of `Type`, an alias read
//! through to what it names. An impl written anywhere else is reported once, at the impl, and
//! takes no part in the overlap check (E220), so it neither reports a second error nor makes
//! another impl one (RFC 0198).

use yan_diag::Span;
use yan_hir as j;

use crate::Cx;
use crate::Ty;
use crate::package::{self, Home, Homes};

/// The code of an impl written outside the module of its trait and of its type.
pub(crate) const CODE: &str = "E222";

/// Whether the impl `it` of the trait `tr` for `for_ty` is written outside the module that declares
/// the trait and the one that declares the type. An impl of the module being elaborated that is
/// is reported; a copied one was reported by its own module's check. An impl whose module, or a
/// for-type an error already stands for, is not known is not judged.
pub(crate) fn misplaced(cx: &mut Cx, it: &j::Item, i: &j::Impl, tr: &str, for_ty: &Ty) -> bool {
    if matches!(for_ty, Ty::Err) {
        return false;
    }
    let homes = &cx.links.homes;
    let own = !it.span.is_pulled();
    // In a unit every impl is copied in from its own module (RFC 0187 D3): one of the unit's
    // root is one a derive made, whose module is not known, as a stage-0 run of it declares it.
    let unit = !cx.links.unit.is_empty();
    let at = if own && !unit {
        Home::default()
    } else {
        match homes.get(&package::impl_key(i)) {
            Some(d) if !unit || d.home != Home::default() => d.home.clone(),
            _ => return false,
        }
    };
    let trait_home = trait_home(homes, tr);
    let type_home = type_home(homes, for_ty);
    if trait_home.as_ref() == Some(&at) || type_home.as_ref() == Some(&at) {
        return false;
    }
    if own {
        report(cx, it.span, tr, for_ty, trait_home, type_home);
    }
    true
}

/// Whether an impl of the module being elaborated that overlaps `first`, a copied impl, is the
/// one to report. Two placed impls in two modules are one in the trait's module and one in the
/// type's, and each module sees the other's: the type's module holds the first impl (17.2 looks
/// there first), so the overlap is reported once, in the trait's module.
pub(crate) fn reports_overlap(cx: &Cx, it: &j::Item, first: &str, for_ty: &Ty) -> bool {
    it.span.is_pulled()
        || first.is_empty()
        || type_home(&cx.links.homes, for_ty) != Some(Home::default())
}

/// The module that declares the trait `tr`, by its name in the linked module; `None` for a std
/// or built-in trait that no module of the package declares.
fn trait_home(homes: &Homes, tr: &str) -> Option<Home> {
    homes
        .get(tr)
        .map(|d| d.home.clone())
        .filter(|h| h.package != "std")
}

/// The module that declares the head type constructor of `t`: a record, sum or newtype by its
/// name, a `dyn` type by its trait's, and a union by its members' when one module declares them
/// all. `None` for a built-in or std type, and for a union whose members are in several modules.
fn type_home(homes: &Homes, t: &Ty) -> Option<Home> {
    match t {
        Ty::Data(n) | Ty::Inst(n, _) => {
            let std = crate::stdlib::class_module(n).is_some();
            Some(package::declared(homes, n, std).home).filter(|h| h.package != "std")
        }
        Ty::Dyn(tr, _) => trait_home(homes, tr),
        Ty::Union(members) => {
            let mut homes_of = members.iter().map(|m| type_home(homes, m));
            let first = homes_of.next()??;
            homes_of
                .all(|h| h.as_ref() == Some(&first))
                .then_some(first)
        }
        _ => None,
    }
}

fn report(
    cx: &mut Cx,
    at: Span,
    tr: &str,
    for_ty: &Ty,
    trait_home: Option<Home>,
    type_home: Option<Home>,
) {
    let ty = match for_ty {
        Ty::Data(n) | Ty::Inst(n, _) => n.clone(),
        t => t.to_string(),
    };
    cx.err(
        CODE,
        at,
        tr,
        yan_diag::message("E222", &[("tr", tr), ("ty", &ty)]),
    );
    // A module of this package can take the impl; a dependency's or std's cannot.
    let mut places: Vec<String> = [trait_home, type_home]
        .into_iter()
        .flatten()
        .filter(|h| h.package.is_empty())
        .map(|h| format!("`{}`", h.module))
        .collect();
    places.dedup();
    let note = match places.as_slice() {
        [] => yan_diag::message("E222.newtype", &[("ty", &ty)]),
        [one] => yan_diag::message("E222.move", &[("places", one)]),
        [a, b] => {
            let places = yan_diag::message("E222.either", &[("a", a), ("b", b)]);
            yan_diag::message("E222.move", &[("places", &places)])
        }
        _ => unreachable!("a trait and a type"),
    };
    if let Some(d) = cx.diags.last_mut() {
        d.notes.push(note);
    }
}
