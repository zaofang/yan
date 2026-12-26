//! Which part of the toolchain decides that a `match` covers its scrutinee (R606, RFC 0223).
//! Yan Core's check decides a match whose scrutinee is a sum, `Option`, `Result`, a tuple or a
//! record, payloads and fields included (D1): elaboration hands it the unguarded cases of a
//! guarded match as a covering `match` (R1368). Elaboration decides the rest itself: `bool`, an
//! integer (R606's guards as facts), a list by its length (D3), and any other type, which only
//! an unguarded wildcard or binder covers (D2).

use crate::Globals;
use crate::ty::Ty;

/// Whether Yan Core's coverage check decides a `match` on `t` (RFC 0223 D1).
pub(crate) fn by_core(g: &Globals, t: &Ty) -> bool {
    match t {
        Ty::Data(d) | Ty::Inst(d, _) => g.sums.contains_key(d) || g.records.contains_key(d),
        Ty::Option(_) | Ty::Result(..) | Ty::Tuple(_) => true,
        // An error was reported for the scrutinee: nothing more is decided here.
        Ty::Err => true,
        Ty::Union(ts) => ts
            .iter()
            .all(|t| matches!(t, Ty::Data(d) | Ty::Inst(d, _) if g.sums.contains_key(d))),
        _ => false,
    }
}

/// Whether `t` is a list whose `match` is decided by length (RFC 0223 D3).
pub(crate) fn by_length(t: &Ty) -> bool {
    matches!(t, Ty::List(_) | Ty::View(_) | Ty::MutView(_))
}

/// E503's message for a `match` on `t`, written `ty`, that elaboration decides is not covered:
/// with the shortest length no case covers, for a list.
pub(crate) fn uncovered(ty: &str, len: Option<i128>) -> String {
    match len {
        Some(n) => yan_diag::message("E503.list_length", &[("t", ty), ("n", &n.to_string())]),
        None => yan_diag::message("E503", &[("t", ty)]),
    }
}
