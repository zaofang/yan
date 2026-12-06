//! E221 in Yan Core: a float is never a `Map` key or `Set` element (7.7, R344, R1375). Floats
//! implement `Eq` by IEEE 754 `==`, under which a NaN is unequal to itself, and no `Hash`; a
//! type that holds a float anywhere is not `Hash` either (#2894 item 1). The elaborator reports
//! the same rule for Yan Agent (`yan_elab::float_keys`); this is the check for Core written by
//! hand, where every value is held under a written type: a `let`, a signature or a field.

use std::collections::{HashMap, HashSet};

use yan_core::ast::{FnDef, Item, ItemKind, Module, Param, StmtKind, TArg, Type};
use yan_core::facts::{Body, Decl};
use yan_core::path::Node;
use yan_diag::{Diagnostic, Span};

use super::{error, qualified};

/// The scalar types that are floats (4.2).
const FLOATS: [&str; 5] = ["f16", "bf16", "f32", "f64", "f128"];

/// E221 for each `Map` key or `Set` element type that holds a float, in each type `m` writes.
pub(crate) fn check(file: &str, src: &str, m: &Module, diags: &mut Vec<Diagnostic>) {
    let decls = yan_core::facts::decls(&m.items);
    let module = m.path.join(".");
    for it in &m.items {
        let item = qualified(&module, &super::attrs::name(&it.kind));
        let mut report = |t: &Type, at: Span| {
            for k in offenders(&decls, t) {
                let k = yan_core::type_text(&k);
                let message = yan_diag::message("E221", &[("t", &k), ("b", "Hash")]);
                let note = yan_diag::message("E221.note_float_key", &[]);
                diags.push(error(file, src, &item, "E221", at, message).with_note(note));
            }
        };
        for (t, at) in signature_types(it) {
            report(t, at);
        }
        yan_core::path::walk(it, &mut |_, n| {
            if let Node::Stmt(s) = n {
                match &s.kind {
                    StmtKind::Let { ty, .. } | StmtKind::ComptimeFor { ty, .. } => {
                        report(ty, s.span)
                    }
                    _ => {}
                }
            }
        });
    }
}

/// Each type `it` writes outside its body, with the span it is reported at.
fn signature_types(it: &Item) -> Vec<(&Type, Span)> {
    let mut out = Vec::new();
    match &it.kind {
        ItemKind::Fn(f) | ItemKind::Gen(f) => fn_types(f, &mut out),
        ItemKind::Inst(i) => fn_types(&i.def, &mut out),
        ItemKind::Trait(t) => t.sigs.iter().for_each(|f| fn_types(f, &mut out)),
        ItemKind::Impl(i) => i.fns.iter().for_each(|f| fn_types(f, &mut out)),
        ItemKind::Record(r) => out.extend(r.fields.iter().map(|f| (&f.ty, it.span))),
        ItemKind::Sum(s) => out.extend(
            (s.variants.iter())
                .flat_map(|v| v.fields.iter().flatten())
                .map(|f| (&f.ty, it.span)),
        ),
        ItemKind::Newtype(n) => out.push((&n.ty, it.span)),
        ItemKind::Const(c) => out.push((&c.ty, it.span)),
        ItemKind::Lazy(l) => out.push((&l.ty, it.span)),
        ItemKind::Test(_) | ItemKind::Extern(_) => {}
    }
    out
}

fn fn_types<'a>(f: &'a FnDef, out: &mut Vec<(&'a Type, Span)>) {
    for p in &f.params {
        if let Param::Value { ty, .. } = p {
            out.push((ty, f.name_span));
        }
    }
    out.push((&f.ret, f.name_span));
    if let Some(t) = &f.fail {
        out.push((t, f.name_span));
    }
}

/// Each `Map` key type and `Set` element type inside `t` that holds a float, outermost first.
/// A record, sum or newtype named in `t` is not entered: its fields are checked where it is
/// declared.
fn offenders(decls: &HashMap<String, Decl>, t: &Type) -> Vec<Type> {
    let mut out = Vec::new();
    walk(decls, t, &mut out);
    out
}

fn walk(decls: &HashMap<String, Decl>, t: &Type, out: &mut Vec<Type>) {
    match t {
        Type::Named(n) => {
            let name = n.path.join(".");
            let keyed = match (name.as_str(), n.args.as_slice()) {
                ("Map", [TArg::Type(k), _]) | ("Set", [TArg::Type(k)]) => Some(k),
                _ => None,
            };
            if let Some(k) = keyed.filter(|_| !decls.contains_key(&name))
                && holds_float(decls, k)
            {
                out.push(k.clone());
            }
            for a in &n.args {
                if let TArg::Type(t) = a {
                    walk(decls, t, out);
                }
            }
        }
        Type::Tuple(ts) | Type::Union(ts) => ts.iter().for_each(|t| walk(decls, t, out)),
        Type::Fn(f) => {
            f.params.iter().for_each(|(_, t)| walk(decls, t, out));
            walk(decls, &f.ret, out);
            if let Some(t) = &f.fail {
                walk(decls, t, out);
            }
        }
        Type::Refined { ty, .. } => walk(decls, ty, out),
        Type::Dyn(_) => {}
    }
}

/// Whether a value of `t` holds a float anywhere: the scalar itself, an element, a field of a
/// record or of a sum's variant, a newtype's base, or a type argument a container stores.
fn holds_float(decls: &HashMap<String, Decl>, t: &Type) -> bool {
    holds(decls, t, &mut HashSet::new())
}

fn holds(decls: &HashMap<String, Decl>, t: &Type, seen: &mut HashSet<String>) -> bool {
    match t {
        Type::Named(n) => {
            let name = n.path.join(".");
            match decls.get(&name) {
                None if n.args.is_empty() => FLOATS.contains(&name.as_str()),
                // A container the program does not declare (`List`, `Option`, `Map`, ...)
                // holds what its type arguments hold.
                None => n.args.iter().any(|a| match a {
                    TArg::Type(t) => holds(decls, t, seen),
                    TArg::Nat(_) => false,
                }),
                Some(d) => {
                    if !seen.insert(yan_core::type_text(t)) {
                        return false;
                    }
                    match d.at(&n.args) {
                        Body::Record(fs) => fs.iter().any(|(_, t)| holds(decls, t, seen)),
                        Body::Sum(vs) => (vs.iter())
                            .flat_map(|(_, fs)| fs)
                            .any(|(_, t)| holds(decls, t, seen)),
                        Body::Newtype(t) => holds(decls, &t, seen),
                        Body::Capability { .. } => false,
                    }
                }
            }
        }
        Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(|t| holds(decls, t, seen)),
        Type::Refined { ty, .. } => holds(decls, ty, seen),
        Type::Dyn(_) | Type::Fn(_) => false,
    }
}
