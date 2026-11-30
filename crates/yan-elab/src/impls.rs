//! A written impl against its trait (10.2, RFC 0115). Every impl has exactly the trait's methods:
//! the ones it defines and the trait's default for each it leaves out (D1). What it defines must
//! match the trait: nothing missing, repeated or foreign, and each definition has the trait's
//! signature with the for-type and the impl's associated types substituted (D2, D3).

use std::collections::HashMap;

use yan_hir as j;

use crate::Cx;
use crate::derived;

const CODE: &str = "E298";

pub(crate) fn check(m: &mut j::Module, cx: &mut Cx) {
    let traits: HashMap<String, (j::Trait, yan_diag::Span)> = m
        .items
        .iter()
        .filter_map(|it| match &it.kind {
            j::ItemKind::Trait(t) => Some((t.name.clone(), (t.clone(), it.name_span))),
            _ => None,
        })
        .collect();
    for it in &mut m.items {
        if derived::site(it, cx).is_some() {
            continue;
        }
        let at = it.name_span;
        let j::ItemKind::Impl(i) = &mut it.kind else {
            continue;
        };
        if i.header {
            continue;
        }
        let [tr] = i.trait_.as_slice() else { continue };
        let Some((t, _)) = traits.get(tr) else {
            continue;
        };
        conform(i, t, at, cx);
    }
}

fn conform(i: &mut j::Impl, t: &j::Trait, at: yan_diag::Span, cx: &mut Cx) {
    let tr = &t.name;
    let mut missing = Vec::new();
    for (k, f) in i.fns.iter().enumerate() {
        let Some((_, sig)) = t.sigs.iter().find(|(_, s)| s.name == f.name) else {
            cx.err(
                CODE,
                f.name_span,
                tr,
                format!("`{}` is not a method of `{tr}`", f.name),
            );
            continue;
        };
        if let Some(first) = i.fns[..k].iter().find(|g| g.name == f.name) {
            cx.err(
                CODE,
                f.name_span,
                tr,
                format!("`{}` is defined a second time", f.name),
            );
            cx.label(first.name_span, "first defined");
        } else if !derived::same_signature(&subst(sig, i, t), &subst(f, i, t)) {
            cx.err(
                CODE,
                f.name_span,
                tr,
                format!(
                    "`{}` does not have the signature `{tr}` declares for it",
                    f.name
                ),
            );
            cx.label(sig.name_span, "declared");
        }
    }
    for (_, s) in &t.sigs {
        if s.body.is_none() && i.fns.iter().all(|f| f.name != s.name) {
            missing.push(format!("method `{}`", s.name));
        }
    }
    for a in &t.assoc {
        if i.assoc.iter().all(|(n, _)| n != a) {
            missing.push(format!("type `{a}`"));
        }
    }
    if !missing.is_empty() {
        cx.err(
            CODE,
            at,
            tr,
            format!("the impl of `{tr}` does not define {}", missing.join(", ")),
        );
    }
    for (k, (n, _)) in i.assoc.iter().enumerate() {
        if !t.assoc.contains(n) {
            cx.err(
                CODE,
                at,
                tr,
                format!("`{n}` is not an associated type of `{tr}`"),
            );
        } else if i.assoc[..k].iter().any(|(m, _)| m == n) {
            cx.err(
                CODE,
                at,
                tr,
                format!("the associated type `{n}` is defined a second time"),
            );
        }
    }
    if let j::Type::Named { path, args } = &i.for_ty
        && let ([name], []) = (path.as_slice(), args.as_slice())
    {
        let name = name.clone();
        for (_, s) in &t.sigs {
            if s.body.is_some() && i.fns.iter().all(|f| f.name != s.name) {
                let mut f = s.clone();
                derived::bind_self(&mut f, &name);
                i.fns.push(f);
            }
        }
    }
}

/// `f` with the for-type for `Self` and the impl's types for the trait's associated types, so a
/// trait's signature and an impl's definition compare as written for the same type.
fn subst(f: &j::FuncDef, i: &j::Impl, t: &j::Trait) -> j::FuncDef {
    let mut f = f.clone();
    let mut sig = |ty: &mut j::Type| {
        let j::Type::Named { path, args } = &*ty else {
            return;
        };
        if !args.is_empty() {
            return;
        }
        let new = match path.as_slice() {
            [s] if s == "Self" => Some(i.for_ty.clone()),
            [n] | [_, n] if t.assoc.contains(n) && (path.len() == 1 || path[0] == "Self") => {
                i.assoc.iter().find(|(a, _)| a == n).map(|(_, a)| a.clone())
            }
            _ => None,
        };
        if let Some(new) = new {
            *ty = new;
        }
    };
    let (params, ret) = (&mut f.params, &mut f.ret);
    for p in params {
        if let j::Param::Value { ty, .. } | j::Param::Pack { ty, .. } = p {
            walk(ty, &mut sig);
        }
    }
    if let Some(r) = ret {
        r.ty.iter_mut()
            .chain(&mut r.fail)
            .for_each(|t| walk(t, &mut sig));
    }
    f
}

fn walk(t: &mut j::Type, v: &mut dyn FnMut(&mut j::Type)) {
    match t {
        j::Type::Named { args, .. } | j::Type::Dyn { args, .. } => {
            for a in args {
                if let j::TArg::Type(t) = a {
                    walk(t, v);
                }
            }
        }
        j::Type::Callable {
            params, ret, fail, ..
        } => {
            params.iter_mut().chain(fail).for_each(|t| walk(t, v));
            walk(ret, v);
        }
        j::Type::Call { .. } | j::Type::None => {}
    }
    v(t);
}
