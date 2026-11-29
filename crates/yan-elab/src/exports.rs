//! Module-level checks on what a package exposes: E909 (12.8) and W834 (8.1, R432).

use std::collections::HashSet;

use yan_hir as j;

use crate::Cx;

/// The symbol an `@export` item has: `name:` when given, else the function's name.
fn symbol(it: &j::Item, fallback: &str) -> Option<String> {
    let d = it.decorators.iter().find(|d| d.path == ["export"])?;
    let named = d.args.as_deref().unwrap_or_default().iter().find_map(|a| {
        match (a.name.as_deref(), &a.kind) {
            (
                Some("name"),
                j::ArgKind::Expr(j::Expr {
                    kind: j::ExprKind::Lit(j::Lit::Str { value, .. }),
                    ..
                }),
            ) => Some(value.clone()),
            _ => None,
        }
    });
    Some(named.unwrap_or_else(|| fallback.to_string()))
}

/// The `@export` functions of `items` with their symbol, name and name span.
pub fn export_symbols(items: &[j::Item]) -> Vec<(String, String, yan_diag::Span)> {
    items
        .iter()
        .filter_map(|it| {
            let j::ItemKind::Func(f) = &it.kind else {
                return None;
            };
            Some((symbol(it, &f.name)?, f.name.clone(), it.name_span))
        })
        .collect()
}

/// E909: two `@export` items of the module have the same symbol.
pub(crate) fn duplicates(items: &[j::Item], cx: &mut Cx) {
    let mut seen: HashSet<String> = HashSet::new();
    for (sym, name, span) in export_symbols(items) {
        if !seen.insert(sym.clone()) {
            cx.err(
                "E909",
                span,
                &name,
                format!("export name `{sym}` is already exported by this module"),
            );
        }
    }
}

fn mentions_error(t: &j::Type) -> bool {
    match t {
        j::Type::Named { path, args } => {
            path.last().is_some_and(|n| n == "Error")
                || args.iter().any(|a| match a {
                    j::TArg::Type(t) => mentions_error(t),
                    _ => false,
                })
        }
        _ => false,
    }
}

/// W834: a `pub` function of a library package whose fail type contains std `Error`.
pub(crate) fn library_error(items: &[j::Item], cx: &mut Cx) {
    if !cx.library {
        return;
    }
    for it in items {
        let j::ItemKind::Func(f) = &it.kind else {
            continue;
        };
        if !it.vis.is_pub() {
            continue;
        }
        if f.ret
            .as_ref()
            .is_some_and(|r| r.fail.iter().any(mentions_error))
        {
            cx.warn(
                "W834",
                it.name_span,
                &f.name,
                format!(
                    "`{}` is public in a library and fails with `Error`; name the failure types",
                    f.name
                ),
            );
        }
    }
}
