//! The type a literal atom takes where it is written straight into a typed position of
//! hand-written Yan Core: an argument, a constructor field, a tuple element (#2894 item 8). The
//! interpreter erases types, so a literal is otherwise its text's value: `0.1` a binary64
//! `Float`, which an `f32` operation refuses and a generic `show[f32]` prints in binary64.
//! Elaboration binds every such literal at a typed `let`, which [`value`] covers.

use std::collections::HashMap;

use yan_core::ast::{Call, Item, ItemKind, Literal, Module, Name, Param, TArg, Type};
use yan_core::facts::{Body, Decl};

use crate::Value;

/// The value literal `l` takes at type `ty`, where its text alone does not give it; `None` where
/// it does. Every site that knows a literal's type reads it through this one function.
///
/// An integer literal at a binary float type is that float (3.4, R656): its value converted once,
/// ties to even, so exact wherever R656 types it, and for a value R656 does not admit the same
/// float native code gives (`parse_int(s) as f64`, `yan-mir`). At `f32` a float literal is its
/// decimal value rounded once to binary32 (IEEE 754 clause 5.12.2), never through binary64,
/// which could round twice (#2892 item 2). At `u128`, an integer literal is a
/// [`Value::U128`], `2**127` and above included (#2923).
pub(crate) fn value(l: &Literal, ty: &Type) -> Option<Value> {
    let n = match ty {
        Type::Named(n) => n,
        Type::Refined { ty, .. } => return value(l, ty),
        _ => return None,
    };
    let [t] = n.path.as_slice() else { return None };
    match (l, t.as_str()) {
        (Literal::Int(s), "f64" | "float") => int_as_float(s).map(Value::Float),
        (Literal::Int(s), "f32") => {
            let (neg, m) = yan_core::ast::int_parts(s)?;
            let x = m as f32;
            Some(Value::F32(if neg && m != 0 { -x } else { x }))
        }
        (Literal::Float(s), "f32") => s.replace('_', "").parse::<f32>().ok().map(Value::F32),
        (Literal::Int(s), "u128") => yan_core::ast::uint128_value(s).map(Value::U128),
        _ => None,
    }
}

/// Integer literal text as a binary64, rounded once, ties to even; `-0` is `+0.0`, the integer
/// zero's float.
fn int_as_float(s: &str) -> Option<f64> {
    let (neg, m) = yan_core::ast::int_parts(s)?;
    let x = m as f64;
    Some(if neg && m != 0 { -x } else { x })
}

/// The type of each argument of `c`, in order, where the callee declares one that a literal
/// can take and the call can give: a parameter of a function `m` declares, its type
/// parameters replaced by the call's type arguments; each operand of a scalar `<op>_f32`,
/// `<op>_f64` or `<op>_u128`; or a `std` parameter whose whole type is a type parameter.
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
    // A method called through its trait (`Scale.scale`) or its type (`P.scale`).
    if let Some(f) = method(m, &c.path) {
        return (f.params.iter())
            .map(|p| match p {
                Param::Value { ty, .. } => Some(ty.clone()),
                _ => None,
            })
            .collect();
    }
    // A scalar op `<op>_<ty>` takes its operands at `ty`; a conversion (`checked_as_i64_u128`,
    // `to_f64_u128`) names its source type in `<op>` and takes that.
    if let Some((op, ty @ ("f32" | "f64" | "u128"))) = name.rsplit_once('_')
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

/// The method `path` names, `Trait.f` or `Type.f`: the trait's signature, or the function of an
/// impl for that type. A literal takes a parameter's type only where that type is concrete, so
/// the signature's `Self` and type parameters give it nothing.
fn method<'m>(m: &'m Module, path: &[Name]) -> Option<&'m yan_core::ast::FnDef> {
    let (f, head) = path.split_last()?;
    let named = |d: &&yan_core::ast::FnDef| d.path.as_slice() == std::slice::from_ref(f);
    m.items.iter().find_map(|it| match &it.kind {
        ItemKind::Trait(t) if t.path == head => t.sigs.iter().find(named),
        ItemKind::Impl(i)
            if i.trait_.path == head || yan_core::type_text(&i.for_ty) == head.join(".") =>
        {
            i.fns.iter().find(named)
        }
        _ => None,
    })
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

/// The type arguments of the value constructor `path` that writes `targs`: those, or where it
/// writes none, the arguments of the type `want` declared for its value when `want` is that
/// record or the sum that declares that variant (`let o: Option[f64] = Some { value: 1 }`).
pub(crate) fn ctor_targs<'a>(
    decls: &HashMap<String, Decl>,
    path: &[Name],
    targs: &'a [TArg],
    want: Option<&'a Type>,
) -> &'a [TArg] {
    let Some(Type::Named(w)) = want else {
        return targs;
    };
    if !targs.is_empty() {
        return targs;
    }
    let names_it = w.path == path
        || matches!(
            (decls.get(&w.path.join(".")), path.last()),
            (Some(Decl { body: Body::Sum(vs), .. }), Some(v)) if vs.iter().any(|(n, _)| n == v)
        );
    if names_it { &w.args } else { targs }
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

/// The type the one-segment name `t` names, such as `f32`.
pub(crate) fn named(t: &str) -> Type {
    Type::Named(yan_core::ast::Named {
        path: vec![t.to_owned()],
        args: Vec::new(),
    })
}
