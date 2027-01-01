//! The `@export` functions of a program (12.7): C calls each through an entry with its C signature
//! (`callback.rs`), which has the C name. Closures and arguments changed in place are refused until
//! they cross.

use super::refusal::Refusal;
use super::y;
use crate::ffi::form::{Export, Form};

/// An export, with the C function that calls it or why it has none.
pub struct Exported<'m> {
    pub symbol: &'m str,
    pub f: &'m y::FnDef,
    pub sig: Result<Export, String>,
}

/// The exports of `m`.
pub fn of(m: &y::Module) -> Vec<Exported<'_>> {
    let decls = yan_core::facts::decls(&m.items);
    (m.items.iter())
        .filter_map(|it| match &it.kind {
            y::ItemKind::Fn(f) => Some(Exported {
                symbol: yan_core::attrs::exported(it)?,
                f,
                sig: crate::ffi::exported(&decls, f),
            }),
            _ => None,
        })
        .collect()
}

/// The C function that frees what the export `symbol` wrote, its result or its error, and the form
/// of that. There is one for each that holds memory.
pub fn frees(symbol: &str, x: &Export) -> Vec<(String, Form)> {
    let of = |f: Option<&Form>, suffix: &str| {
        let f = f.filter(|f| f.owns())?;
        Some((format!("{symbol}_{suffix}"), f.clone()))
    };
    let each = [of(Some(&x.ret), "free"), of(x.fails.as_ref(), "free_err")];
    each.into_iter().flatten().collect()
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
