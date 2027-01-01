//! The `@export` functions of a program (12.7): C calls each through an entry with its C signature
//! (`callback.rs`), which has the C name. What the C profile holds besides scalars and pointers,
//! `fail E` and capabilities are refused until they cross.

use super::refusal::Refusal;
use super::y;
use crate::ffi::{self, Callback};

pub(super) struct Exported<'m> {
    pub symbol: &'m str,
    pub f: &'m y::FnDef,
    pub sig: Result<Callback, String>,
}

pub(super) fn of(m: &y::Module) -> Vec<Exported<'_>> {
    let decls = yan_core::facts::decls(&m.items);
    (m.items.iter())
        .filter_map(|it| match &it.kind {
            y::ItemKind::Fn(f) => Some(Exported {
                symbol: yan_core::attrs::exported(it)?,
                f,
                sig: ffi::exported(&decls, f),
            }),
            _ => None,
        })
        .collect()
}

/// The exports of `m` that native code gives no C name yet, each at its function.
pub fn refused_exports(m: &y::Module) -> Vec<Refusal> {
    let refused = |e: Exported| {
        Some(Refusal {
            what: e.sig.err()?,
            at: Some(e.f.name_span),
            item: Some(e.f.path.join(".")),
            code: None,
        })
    };
    of(m).into_iter().filter_map(refused).collect()
}
