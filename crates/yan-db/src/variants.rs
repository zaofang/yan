//! The files of one module of `ffi/` for different systems (12.1, RFC 0132 D5): `libc.linux.yn` beside
//! `libc.macos.yn`. Each declares the same names with the same types, so what uses the module is the
//! same on every system. What may differ is what the systems differ in: the library to link, a
//! function's body, a constant's value, what a newtype holds and the private parts.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Debug;
use std::path::Path;

use yan_core::ast::Vis;
use yan_hir::{Item, ItemKind, Module, TypeRhs, XItem};

use crate::foreign::parsed;
use crate::layout::{Issue, by_system};

/// E024 on each file that declares other names or types than the first of its module.
pub fn issues(root: &Path, served: Option<&Path>) -> Vec<Issue> {
    let mut out = Vec::new();
    for (module, files) in by_system(root, served) {
        // A file that does not parse is reported where it is the target's.
        let mut read = (files.iter()).filter_map(|f| Some((f, surface(&parsed(f, served)?))));
        let Some((first, want)) = read.next() else {
            continue;
        };
        for (file, got) in read {
            let names: BTreeSet<&String> = want.keys().chain(got.keys()).collect();
            let differ: Vec<String> = names
                .into_iter()
                .filter(|n| want.get(*n) != got.get(*n))
                .map(|n| format!("`{n}`"))
                .collect();
            if differ.is_empty() {
                continue;
            }
            out.push(Issue {
                file: file.clone(),
                message: yan_diag::message(
                    "E024.variant",
                    &[
                        ("module", &module.join(".")),
                        ("first", &first.display().to_string()),
                        ("names", &differ.join(", ")),
                    ],
                ),
            });
        }
    }
    out
}

/// `x` as text without the places in the source that it names.
fn text(x: &impl Debug) -> String {
    let all = format!("{x:?}");
    let mut parts = all.split("Span {");
    let mut out = parts.next().unwrap_or_default().to_owned();
    for p in parts {
        out.push_str(p.split_once('}').map_or("", |(_, rest)| rest));
    }
    out
}

/// What another module can use of `m`, by name.
fn surface(m: &Module) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for it in &m.items {
        if let ItemKind::Extern(x) = &it.kind {
            for item in &x.items {
                let (name, is) = match item {
                    XItem::Fn {
                        safe,
                        name,
                        params,
                        variadic,
                        ret,
                        uses_none,
                        nonblocking,
                        ..
                    } => (
                        name,
                        text(&(safe, params, variadic, ret, uses_none, nonblocking)),
                    ),
                    XItem::Static { safe, name, ty, .. } => (name, text(&(safe, ty))),
                    XItem::Type { name, drop } => (name, text(drop)),
                };
                out.insert(name.clone(), format!("{} {} {is}", x.abi, x.lib));
            }
        } else if it.vis != Vis::Private
            && let Some(is) = declared(it)
        {
            out.insert(it.kind.name().to_owned(), is);
        }
    }
    out
}

fn declared(it: &Item) -> Option<String> {
    Some(match &it.kind {
        ItemKind::Func(f) | ItemKind::Sub(f) => text(&(
            f.unsafe_at.is_some(),
            &f.tparams,
            &f.params,
            &f.ret,
            &f.uses,
        )),
        ItemKind::Record(r) => {
            let seen: Vec<_> = (r.fields.iter())
                .filter(|f| f.vis != Vis::Private)
                .map(|f| (&f.name, &f.ty))
                .collect();
            text(&("record", &r.tparams, seen))
        }
        ItemKind::Type(t) => match &t.rhs {
            TypeRhs::Newtype(_) => text(&("newtype", &t.tparams)),
            rhs => text(&(&t.tparams, rhs)),
        },
        ItemKind::Trait(t) => text(t),
        ItemKind::Const { ty, .. } => text(&("const", ty)),
        ItemKind::Lemma(_) | ItemKind::Verbatim(_) | ItemKind::Impl(_) | ItemKind::Extern(_) => {
            return None;
        }
    })
}
