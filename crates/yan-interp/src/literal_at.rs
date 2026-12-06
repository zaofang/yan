//! The type a literal atom takes where it is written straight into a typed position of
//! hand-written Yan Core: an argument, a constructor field, a tuple element (#2894 item 8). The
//! interpreter erases types, so a literal is otherwise its text's value: `0.1` a binary64
//! `Float`, which an `f32` operation refuses and a generic `show[f32]` prints in binary64.
//! Elaboration binds every such literal at a typed `let`, which `compile::typed_of` covers.

use std::collections::HashMap;

use yan_core::ast::{Call, Item, ItemKind, Module, Name, Param, TArg, Type};
use yan_core::facts::{Body, Decl};

/// The type of each argument of `c`, in order, where the callee declares one that a literal
/// can take and the call can give: a parameter of a function `m` declares, its type
/// parameters replaced by the call's type arguments; each operand of a scalar `<op>_f32` or
/// `<op>_u128`; or a `std` parameter whose whole type is a type parameter.
pub(crate) fn args(m: &Module, c: &Call, declared: bool) -> Vec<Option<Type>> {
    let name = c.path.join(".");
    if declared {
        let Some(f) = m.items.iter().find_map(|it| def(it, &name, &c.targs)) else {
            return Vec::new();
        };
        return f
            .params
            .iter()
            .map(|p| match p {
                Param::Value { ty, .. } if f.tparams.len() == c.targs.len() => {
                    Some(yan_core::subst::apply(ty, &f.tparams, &c.targs))
                }
                Param::Value { ty, .. } if f.tparams.is_empty() => Some(ty.clone()),
                _ => None,
            })
            .collect();
    }
    // A scalar op `<op>_<ty>` takes its operands at `ty`; a conversion (`checked_as_i64_u128`,
    // `to_f64_u128`) names its source type in `<op>` and takes that.
    if let Some((op, ty @ ("f32" | "u128"))) = name.rsplit_once('_')
        && !name.contains('.')
        && !op.split('_').any(is_scalar)
    {
        return vec![Some(named(ty)); c.args.len()];
    }
    let Some(id) = yan_std::registry::id(&name) else {
        return Vec::new();
    };
    yan_std::registry::type_param_args(yan_std::registry::entry(id))
        .into_iter()
        .map(|i| match c.targs.get(i?)? {
            TArg::Type(t) => Some(t.clone()),
            TArg::Nat(_) => None,
        })
        .collect()
}

/// The function item `it` declares as `name`, or the instance of it at `targs`.
fn def<'m>(it: &'m Item, name: &str, targs: &[TArg]) -> Option<&'m yan_core::ast::FnDef> {
    match &it.kind {
        ItemKind::Fn(f) | ItemKind::Gen(f) if f.path.join(".") == name => Some(f),
        ItemKind::Inst(i) if i.def.path.join(".") == name && i.args == targs => Some(&i.def),
        _ => None,
    }
}

/// The type of each field of the value constructor `path` at `targs`, by name: a record's
/// fields, or a sum variant's.
pub(crate) fn fields(
    decls: &HashMap<String, Decl>,
    path: &[Name],
    targs: &[TArg],
) -> Vec<(Name, Type)> {
    if let Some(Body::Record(fs)) = decls.get(&path.join(".")).map(|d| d.at(targs)) {
        return fs;
    }
    let Some((variant, sum)) = path.split_last() else {
        return Vec::new();
    };
    let variant_of = |d: &Decl| match d.at(targs) {
        Body::Sum(vs) => vs.into_iter().find(|(n, _)| n == variant).map(|(_, fs)| fs),
        _ => None,
    };
    if !sum.is_empty() {
        return decls
            .get(&sum.join("."))
            .and_then(variant_of)
            .unwrap_or_default();
    }
    // A variant written bare: its one sum, if only one declares it.
    let mut found = decls.values().filter_map(variant_of);
    match (found.next(), found.next()) {
        (Some(fs), None) => fs,
        _ => Vec::new(),
    }
}

/// Whether `t` names a scalar type, as an intrinsic's name spells it.
fn is_scalar(t: &str) -> bool {
    matches!(
        t,
        "i8" | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "int"
            | "bigint"
            | "bool"
            | "f16"
            | "bf16"
            | "f32"
            | "f64"
            | "f128"
    )
}

fn named(t: &str) -> Type {
    Type::Named(yan_core::ast::Named {
        path: vec![t.to_owned()],
        args: Vec::new(),
    })
}
