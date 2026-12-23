//! The std types a std item names, resolved in std (17.2, R1498, R1274, R801; #4110).
//!
//! A type name written in a module resolves to the module's own type before a std type
//! (R1274), and a std item's signature and fields are written in std, so they resolve in std
//! whatever the calling module declares: `chr(n: int) -> char fail EncodingError` fails with
//! `std.encoding`'s `EncodingError` beside a module's own `class EncodingError`, as a callee's
//! types resolve in the callee's scope in Rust, OCaml and Python modules. Elaboration declares
//! one std type per bare name in the module, so a std type that a std item the module reaches
//! names, and that the module declares too, is copied in under its full path
//! `std.<module>.<name>`, which no module item can take.

use std::collections::{HashMap, HashSet};

use yan_hir as j;

use super::{STD, own_names, reached};

/// The std types the module shadows that its std items name, by bare name, to the Core name
/// their copy has, `std.<module>.<name>`.
pub(crate) type Shadow = HashMap<String, String>;

/// The [`Shadow`] of `m`: the std classes and sums that `m` declares under the same name and
/// that a std function `m` reaches names in its signature, a field of a std type that `m`
/// declares (`registered`, by bare name) or of such a shadowed type names, or `m` names
/// through their module (`encoding.EncodingError`, R1274).
pub(super) fn of(m: &j::Module, registered: &[&str]) -> Shadow {
    let own = own_names(m);
    let mut todo: Vec<String> = (crate::refs::of(m).qualified.into_iter())
        .filter(|(module, n)| {
            super::class_module(n).or_else(|| super::sum_module(n)) == Some(module.as_str())
        })
        .map(|(_, n)| n)
        .collect();
    for (_, d) in reached(m) {
        for p in &d.def.params {
            if let j::Param::Value { ty, .. } = p {
                names(ty, &mut todo);
            }
        }
        if let Some(r) = &d.def.ret {
            r.ty.iter().chain(&r.fail).for_each(|t| names(t, &mut todo));
        }
    }
    for n in registered {
        fields(n, &mut todo);
    }
    let mut out = Shadow::new();
    let mut seen = HashSet::new();
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) || !own.contains(n.as_str()) {
            continue;
        }
        let module = STD
            .classes
            .get(&n)
            .map(|c| c.module)
            .or_else(|| STD.sums.get(&n).map(|(m, _)| *m));
        let Some(module) = module else { continue };
        out.insert(n.clone(), yan_core::std_copy::path(module, &n));
        fields(&n, &mut todo);
    }
    out
}

/// The bare name of `name`: the std type a copy under its full path stands for, else `name`.
pub(crate) fn bare(name: &str) -> &str {
    let last = yan_core::std_copy::bare(name);
    let module =
        (STD.classes.get(last).map(|c| c.module)).or_else(|| STD.sums.get(last).map(|(m, _)| *m));
    if module.is_some_and(|m| yan_core::std_copy::path(m, last) == name) {
        last
    } else {
        name
    }
}

/// The type names the fields of std class or sum `name` write.
fn fields(name: &str, out: &mut Vec<String>) {
    if let Some(c) = STD.classes.get(name) {
        c.class.fields.iter().for_each(|f| names(&f.ty, out));
    }
    if let Some((
        _,
        j::TypeDef {
            rhs: j::TypeRhs::Sum(vs),
            ..
        },
    )) = STD.sums.get(name)
    {
        let fs = vs.iter().flat_map(|v| &v.fields);
        fs.for_each(|f| names(&f.ty, out));
    }
}

/// The type names `t` writes, a std one written through `std.<module>` by its last segment.
fn names(t: &j::Type, out: &mut Vec<String>) {
    match t {
        j::Type::Named { path, args } | j::Type::Dyn { path, args } => {
            match path.as_slice() {
                [n] => out.push(n.clone()),
                [std, _, n] if std == "std" => out.push(n.clone()),
                _ => {}
            }
            for a in args {
                if let j::TArg::Type(t) = a {
                    names(t, out);
                }
            }
        }
        j::Type::Callable {
            params, ret, fail, ..
        } => {
            params.iter().chain([&**ret]).for_each(|p| names(p, out));
            fail.iter().for_each(|p| names(p, out));
        }
        j::Type::Call { .. } | j::Type::None => {}
    }
}
