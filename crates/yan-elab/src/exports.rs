//! Module-level checks on what a package exposes: E909 (12.8) and W834 (8.1, R432).

use std::collections::{HashMap, HashSet};

use yan_core::ast as y;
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

/// The Yan Core attribute that keeps the C name of `it`, a function copied from another module
/// under that module's name or one of the module's own.
pub(crate) fn attr(it: &j::Item) -> Option<y::Attr> {
    let j::ItemKind::Func(f) = &it.kind else {
        return None;
    };
    let own = f.name.rsplit('.').next().unwrap_or(&f.name);
    Some(y::Attr {
        name: yan_core::attrs::EXPORT.into(),
        args: Some(vec![y::AttrArg {
            name: None,
            value: y::ConstVal::Lit(y::Literal::Str(symbol(it, own)?)),
        }]),
    })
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

/// The names that the extern blocks of `items` have of a C library, each with the library.
pub fn imported_symbols(items: &[j::Item]) -> HashMap<&str, &str> {
    let mut out = HashMap::new();
    for it in items {
        let j::ItemKind::Extern(x) = &it.kind else {
            continue;
        };
        for i in &x.items {
            if let j::XItem::Fn { name, .. } | j::XItem::Static { name, .. } = i {
                out.entry(name.as_str()).or_insert(x.lib.as_str());
            }
        }
    }
    out
}

/// E909: two `@export` items of the module have the same symbol, or one has that of a C function
/// that the module calls; the names of what frees the result of an export are its own too.
pub(crate) fn duplicates(items: &[j::Item], cx: &mut Cx) {
    let mut seen: HashSet<String> = HashSet::new();
    let imported = imported_symbols(items);
    let freed: HashMap<&str, (&str, &str)> = (imported.iter())
        .filter_map(|(sym, lib)| Some((yan_core::attrs::frees(sym)?, (*sym, *lib))))
        .collect();
    let exports = export_symbols(items);
    for (sym, name, span) in &exports {
        let mut no = |id: &str, args: &[(&str, &str)]| {
            cx.err("E909", *span, name, yan_diag::message(id, args));
        };
        if let Some(lib) = imported.get(sym.as_str()) {
            no("E909.export_name_imported", &[("sym", sym), ("lib", lib)]);
        }
        if let Some((free, lib)) = freed.get(sym.as_str()) {
            let args = [("sym", *free), ("of", sym.as_str()), ("lib", *lib)];
            no("E909.frees_name_imported", &args);
        }
        if !seen.insert(sym.clone()) {
            no("E909.export_name_already", &[("sym", sym)]);
        }
        if let Some(of) = yan_core::attrs::frees(sym)
            && exports.iter().any(|(s, ..)| s == of)
        {
            no("E909.export_name_frees", &[("sym", sym), ("of", of)]);
        }
    }
}

/// The module's type names as W834 reads them: its aliases, by name to their members, and
/// whether it declares a nominal `Error` of its own.
struct Names<'a> {
    aliases: HashMap<&'a str, &'a [j::Type]>,
    own: bool,
}

impl<'a> Names<'a> {
    fn of(items: &'a [j::Item]) -> Self {
        let mut aliases = HashMap::new();
        let mut own = false;
        for it in items {
            match &it.kind {
                j::ItemKind::Type(j::TypeDef {
                    name,
                    rhs: j::TypeRhs::Alias(ms),
                    ..
                }) => {
                    aliases.insert(name.as_str(), ms.as_slice());
                }
                k @ (j::ItemKind::Record(_) | j::ItemKind::Type(_)) => {
                    own |= k.name() == "Error";
                }
                _ => {}
            }
        }
        Names { aliases, own }
    }

    /// Whether `t` names std `Error`: through a module, bare where the module declares no
    /// nominal `Error` of its own, which the bare name would name instead, or through an alias
    /// of the module whose members do, `type Error = error.Error` (R1274, #4125). `seen` holds
    /// the aliases being followed.
    fn mentions_error(&self, t: &j::Type, seen: &mut Vec<&'a str>) -> bool {
        let j::Type::Named { path, args } = t else {
            return false;
        };
        let named = match path.as_slice() {
            [n] => match self.aliases.get_key_value(n.as_str()) {
                Some((&a, ms)) if !seen.contains(&a) => {
                    seen.push(a);
                    let hit = ms.iter().any(|m| self.mentions_error(m, seen));
                    seen.pop();
                    hit
                }
                Some(_) => false,
                None => n == "Error" && !self.own,
            },
            p => p.last().is_some_and(|n| n == "Error"),
        };
        named
            || args.iter().any(|a| match a {
                j::TArg::Type(t) => self.mentions_error(t, seen),
                _ => false,
            })
    }
}

/// W834: a `pub` function of a library package whose fail type contains std `Error`.
pub(crate) fn library_error(items: &[j::Item], cx: &mut Cx) {
    if !cx.library {
        return;
    }
    let names = Names::of(items);
    for it in items {
        let j::ItemKind::Func(f) = &it.kind else {
            continue;
        };
        if !it.vis.is_pub() {
            continue;
        }
        if f.ret
            .as_ref()
            .is_some_and(|r| (r.fail.iter()).any(|t| names.mentions_error(t, &mut Vec::new())))
        {
            cx.warn(
                "W834",
                it.name_span,
                &f.name,
                yan_diag::message("W834", &[("name", &f.name)]),
            );
        }
    }
}
