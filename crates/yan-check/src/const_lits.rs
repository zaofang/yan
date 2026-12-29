//! E201 where an integer literal in a constant's value, or in a record or variant field's
//! default, does not fit the scalar type it is written at (R656, #4560): a value outside an
//! integer type's range, or one a binary float type does not hold exactly. The decision is
//! `yan_core::lit_fit::int_lit_fits`, the one a binding's literal meets (`Cx::fits`) and the
//! elaborator's; a tuple's parts and a list's elements are read at their own types. A constant
//! carries no span of its own, so the error is at its item.

use yan_core::ast::{ConstVal, Field, ItemKind, Literal, Module, Type};
use yan_core::lent::elem_ty;
use yan_core::lit_fit::int_lit_fits;
use yan_diag::Diagnostic;

use super::{error, qualified};

/// E201 for each integer literal in `m`'s constants and field defaults that its type cannot hold.
pub(crate) fn check(file: &str, src: &str, m: &Module, diags: &mut Vec<Diagnostic>) {
    let module = m.path.join(".");
    for it in &m.items {
        let mut at_types: Vec<(&Type, &ConstVal)> = Vec::new();
        match &it.kind {
            ItemKind::Const(c) => at_types.push((&c.ty, &c.value)),
            ItemKind::Record(r) => at_types.extend(defaults(&r.fields)),
            ItemKind::Sum(s) => {
                for fs in s.variants.iter().filter_map(|v| v.fields.as_deref()) {
                    at_types.extend(defaults(fs));
                }
            }
            _ => continue,
        }
        let item = qualified(&module, &super::attrs::name(&it.kind));
        for (ty, v) in at_types {
            for (text, t) in misfits(ty, v) {
                let hint = if t == "i64" { "; use `bigint`" } else { "" };
                let msg = yan_diag::message(
                    "E201.does_fit",
                    &[("text", text), ("t", &t), ("hint", hint)],
                );
                diags.push(error(file, src, &item, "E201", it.span, msg));
            }
        }
    }
}

/// Each field of `fs` that has a default, at its type.
fn defaults(fs: &[Field]) -> impl Iterator<Item = (&Type, &ConstVal)> {
    fs.iter().filter_map(|f| Some((&f.ty, f.default.as_ref()?)))
}

/// Each integer literal of `v` with the scalar type it is written at, where that type cannot
/// hold it.
fn misfits<'v>(ty: &Type, v: &'v ConstVal) -> Vec<(&'v str, String)> {
    let mut ty = ty;
    while let Type::Refined { ty: base, .. } = ty {
        ty = base;
    }
    match (v, ty) {
        (ConstVal::Lit(Literal::Int(text)), Type::Named(n))
            if n.args.is_empty() && n.path.len() == 1 =>
        {
            match int_lit_fits(text, &n.path[0]) {
                Some(false) => vec![(text.as_str(), n.path[0].to_string())],
                _ => Vec::new(),
            }
        }
        (ConstVal::Tuple(vs), Type::Tuple(ts)) if vs.len() == ts.len() => {
            vs.iter().zip(ts).flat_map(|(v, t)| misfits(t, v)).collect()
        }
        (ConstVal::List(vs), Type::Named(n)) => match elem_ty(n) {
            Some(e) => vs.iter().flat_map(|v| misfits(&e, v)).collect(),
            None => Vec::new(),
        },
        _ => Vec::new(),
    }
}
