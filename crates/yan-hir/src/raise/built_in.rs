//! Yan Core's type words beside a module's own type of their name (17.2, R1274, R1498, RFC 0234
//! D3, #4447, #4450). A module that declares its own `record Unit` names it by `Unit`, and Yan
//! Core spells the built-in `std.prelude.Unit` there (`yan_core::std_copy::spelled`), so which
//! one a bare `Unit` is depends on the module being raised. [`raise`] fixes the set of the
//! built-in std types the module declares a type of the name of while it raises the module, as
//! elaboration does while it lowers one, and [`unit`] and [`c_str`] read a type by it.
//!
//! The view writes the built-in where the surface has its own spelling of it: `None` for the
//! unit, `str` for the string (Yan Agent's `Str` is the HIR name of `str`, 16.3), and the
//! `c"..."` literal for a string literal bound at `CStr`. `std.ffi.CStr` is otherwise named
//! through its std module, `ffi.CStr`, as every built-in std type is (`std_copy::written`).

use std::cell::RefCell;
use std::collections::HashSet;

use yan_core::ast as y;

use super::{R, Raised, Std, TriviaTable};
use crate::{Expr, ExprKind, Lit};

thread_local! {
    /// The built-in std types, by Yan Core name, that the module being raised declares a type
    /// of the name of.
    static OWN: RefCell<HashSet<String>> = RefCell::new(HashSet::new());
}

/// `m` as HIR ([`super::raised`]), with the built-in std types it declares a type of the name
/// of fixed while it is raised. The set before is back when the raise returns or unwinds.
pub fn raise(m: &y::Module, trivia: &TriviaTable, std: &dyn Std) -> R<Raised> {
    struct Restore(HashSet<String>);
    impl Drop for Restore {
        fn drop(&mut self) {
            OWN.with(|s| *s.borrow_mut() = std::mem::take(&mut self.0));
        }
    }
    let own = (m.items.iter())
        .filter_map(|it| match &it.kind {
            y::ItemKind::Record(r) => Some(&r.path),
            y::ItemKind::Sum(s) => Some(&s.path),
            y::ItemKind::Newtype(n) => Some(&n.path),
            _ => None,
        })
        .filter_map(|p| match p.as_slice() {
            [n] if yan_core::std_copy::built_in_module(n).is_some() => Some(n.clone()),
            _ => None,
        })
        .collect();
    let _restore = Restore(OWN.with(|s| std::mem::replace(&mut *s.borrow_mut(), own)));
    super::raised(m, trivia, std)
}

/// The built-in std type word that Core type `t` names in the module being raised: a bare
/// `Unit`, `Str` or `CStr` the module declares no type of, or its full path, `std.prelude.Unit`.
fn word(t: &y::Type) -> Option<&str> {
    let y::Type::Named(n) = t else { return None };
    let [p] = n.path.as_slice() else { return None };
    if !n.args.is_empty() {
        return None;
    }
    match yan_core::std_copy::built_in(p) {
        Some(b) => Some(b),
        None if yan_core::std_copy::built_in_module(p).is_none() => None,
        None if OWN.with(|s| s.borrow().contains(p)) => None,
        None => Some(p),
    }
}

/// Whether `t` is the built-in `Unit`, never a module's own `record Unit` (#4450).
pub(super) fn unit(t: &y::Type) -> bool {
    word(t) == Some("Unit")
}

/// The HIR type of `t` when the surfaces have their own spelling of the built-in it is: `None`
/// for the built-in `Unit`, and `Str` (Yan Agent's `str`, 16.3) for `std.text.Str`. `None` for
/// any other type: a module's own `Unit`, the bare `Str`, and `std.ffi.CStr`, which is named
/// through its std module.
pub(super) fn hir(t: &y::Type) -> Option<crate::Type> {
    match word(t)? {
        "Unit" => Some(crate::Type::None),
        "Str" if matches!(t, y::Type::Named(n) if n.path != ["Str"]) => Some(crate::Type::Named {
            path: vec!["Str".into()],
            args: Vec::new(),
        }),
        _ => None,
    }
}

/// `value`, bound at Core type `t`, as the surfaces write it: a string literal bound at the
/// built-in `CStr` is a C string literal, `c"..."` (12.1, #4450); Yan Core has one string
/// literal (#2823).
pub(super) fn c_str(mut value: Expr, t: &y::Type) -> Expr {
    if word(t) == Some("CStr")
        && let ExprKind::Lit(Lit::Str { prefix, .. }) = &mut value.kind
        && prefix.is_empty()
    {
        *prefix = "c".into();
    }
    value
}
