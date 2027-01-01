//! A written impl against its trait (10.2, RFC 0115). Every impl has exactly the trait's methods:
//! the ones it defines and the trait's default for each it leaves out (D1). What it defines must
//! match the trait: nothing missing, repeated or foreign, and each definition has the trait's
//! signature with the for-type and the impl's associated types substituted (D2, D3).

use std::collections::HashMap;

use yan_core::derive::STD_UNSAFE;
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
    let own = cx.module_options();
    for it in &m.items {
        if cx.links.item_options(it, own).ffi {
            continue;
        }
        let (name, unsafe_, fns): (&str, bool, Vec<&j::FuncDef>) = match &it.kind {
            j::ItemKind::Trait(t) => (&t.name, t.unsafe_, t.sigs.iter().map(|(_, f)| f).collect()),
            j::ItemKind::Impl(i) => (
                i.trait_.last().map_or("impl", String::as_str),
                i.unsafe_,
                i.fns.iter().map(|(_, f)| f).collect(),
            ),
            _ => continue,
        };
        if unsafe_ && matches!(it.kind, j::ItemKind::Trait(_)) {
            cx.err(
                "E901",
                it.name_span,
                name,
                yan_diag::message("E901.unsafe_belongs_ffi", &[]),
            );
        }
        // An unsafe method outside ffi is reported once, at the item when it is unsafe too.
        if !unsafe_ {
            for at in fns.iter().filter_map(|f| f.unsafe_at) {
                cx.err(
                    "E901",
                    at,
                    name,
                    yan_diag::message("E901.unsafe_belongs_ffi", &[]),
                );
            }
        }
    }
    for it in &mut m.items {
        if derived::site(it, cx).is_some() {
            continue;
        }
        let ffi = cx.links.item_options(it, own).ffi;
        let (at, span) = (it.name_span, it.span);
        let j::ItemKind::Impl(i) = &mut it.kind else {
            continue;
        };
        let Some(tr) = i.trait_.last() else { continue };
        let unsafe_trait = traits
            .get(tr)
            .map_or(STD_UNSAFE.contains(&tr.as_str()), |(t, _)| t.unsafe_);
        unsafe_marker(i.unsafe_, unsafe_trait, ffi, tr, at, cx);
        if let Some((t, _)) = traits.get(tr) {
            let written = i.fns.len();
            conform(i, t, true, at, cx);
            for (_, f) in &i.fns[written..] {
                crate::package::inherit_method(&mut cx.links.homes, i, &f.name, &t.name);
            }
            // The trait keeps each default body in Yan Core (RFC 0115 D1); its specializations
            // here are named so that `raise` prints the body once, in the trait (#2808).
            let kept = |m: &str| {
                t.sigs
                    .iter()
                    .any(|(_, f)| f.name == m && crate::defaults::kept(f))
            };
            for (_, f) in i.fns[written..].iter().filter(|(_, f)| kept(&f.name)) {
                cx.marks.push(crate::marks::Pending {
                    span,
                    kind: crate::marks::Kind::Item,
                    call: None,
                    mark: yan_surface::Mark::DefaultBody(f.name.clone()),
                });
            }
        } else if let [one] = i.trait_.as_slice()
            && let Some((_, t)) = crate::stdlib::std_trait(one)
        {
            // A trait of the std sources is checked against its one declaration there (#2668);
            // its spans are in that source, so nothing is labelled at them.
            conform(i, t, false, at, cx);
        } else {
            std_conform(i, tr.clone(), at, cx);
        }
    }
}

/// An impl's `unsafe` matches its trait's (E920), and an `unsafe impl` is in an ffi module (E901):
/// `ffi` tells whether the impl's own module is one, which a copied item's reader need not be.
fn unsafe_marker(
    is_unsafe: bool,
    unsafe_trait: bool,
    ffi: bool,
    tr: &str,
    at: yan_diag::Span,
    cx: &mut Cx,
) {
    if is_unsafe != unsafe_trait {
        let key = if unsafe_trait { "E920" } else { "E920.safe" };
        cx.err("E920", at, tr, yan_diag::message(key, &[("tr", tr)]));
    } else if is_unsafe && !ffi {
        cx.err(
            "E901",
            at,
            tr,
            yan_diag::message("E901.unsafe_belongs_ffi", &[]),
        );
    }
}

/// The std traits with no declaration of their own (RFC 0115 D4): `From[E]` has one function
/// `convert(e: E) -> Self`, and `Index[K]` one subscript `at(self, k: K)`.
fn methods(i: &j::Impl) -> Vec<&j::FuncDef> {
    i.fns.iter().map(|(_, f)| f).collect()
}

fn std_conform(i: &j::Impl, tr: String, at: yan_diag::Span, cx: &mut Cx) {
    let (members, want, arity) = match (tr.as_str(), i.args.as_slice()) {
        ("From", [_]) => (methods(i), "convert", 1),
        ("Index", [_]) => (i.subs.iter().map(|(_, f)| f).collect(), "at", 2),
        _ => return,
    };
    for f in i.fns.iter().chain(&i.subs).map(|(_, f)| f) {
        if f.unsafe_at.is_some() {
            cx.err(
                CODE,
                f.name_span,
                &tr,
                yan_diag::message(
                    "E298.safe_method",
                    &[("name", f.name.as_str()), ("tr", tr.as_str())],
                ),
            );
        }
    }
    let (other, kind) = if tr == "From" {
        (i.subs.iter().map(|(_, f)| f).collect(), "subscript")
    } else {
        (methods(i), "method")
    };
    for f in other {
        cx.err(
            CODE,
            f.name_span,
            &tr,
            yan_diag::message(
                "E298",
                &[
                    ("name", &f.name.to_string()),
                    ("kind", kind),
                    ("tr", &tr.to_string()),
                ],
            ),
        );
    }
    for (k, f) in members.iter().enumerate() {
        if f.name != want {
            cx.err(
                CODE,
                f.name_span,
                &tr,
                yan_diag::message(
                    "E298.member",
                    &[("name", &f.name.to_string()), ("tr", &tr.to_string())],
                ),
            );
        } else if let Some(first) = members[..k].iter().find(|g| g.name == want) {
            cx.err(
                CODE,
                f.name_span,
                &tr,
                yan_diag::message("E298.defined_second_time", &[("want", want)]),
            );
            cx.label(
                first.name_span,
                &yan_diag::message("E298.label_first_defined", &[]),
            );
        } else if !std_signature(f, i, tr == "From", arity) {
            cx.err(
                CODE,
                f.name_span,
                &tr,
                yan_diag::message(
                    "E298.does_signature_declares",
                    &[("want", want), ("tr", &tr.to_string())],
                ),
            );
        }
    }
    if members.iter().all(|f| f.name != want) {
        cx.err(
            CODE,
            at,
            &tr,
            yan_diag::message(
                "E298.impl_does_define",
                &[("tr", &tr.to_string()), ("want", want)],
            ),
        );
    }
    if !i.assoc.is_empty() {
        cx.err(
            CODE,
            at,
            &tr,
            yan_diag::message("E298.associated_types", &[("tr", &tr.to_string())]),
        );
    }
}

/// `convert(e: E) -> Self` with no `fail` and no `uses`, or `at(self, k: K)` with any result.
fn std_signature(f: &j::FuncDef, i: &j::Impl, from: bool, arity: usize) -> bool {
    let key = &i.args[0];
    let mut want = f.clone();
    if f.params.len() != arity {
        return false;
    }
    let Some(j::Param::Value { ty, .. }) = want.params.last_mut() else {
        return false;
    };
    *ty = key.clone();
    if from {
        want.uses = None;
        want.ret = Some(j::RetType {
            ty: Some(i.for_ty.clone()),
            fail: Vec::new(),
            from: Vec::new(),
        });
    }
    derived::same_signature(&want, f)
}

fn pres(f: &j::FuncDef) -> Vec<&j::Expr> {
    (f.body.iter().flat_map(|b| &b.contracts))
        .filter_map(|c| match c {
            j::Contract::Pre(e) => Some(e),
            _ => None,
        })
        .collect()
}

/// `local`: `t` is declared in the package, so its signatures are labelled where they are written,
/// in its own module's file for a trait copied from another (R290).
fn conform(i: &mut j::Impl, t: &j::Trait, local: bool, at: yan_diag::Span, cx: &mut Cx) {
    let tr = &t.name;
    let mut missing = Vec::new();
    for (k, (_, f)) in i.fns.iter().enumerate() {
        let Some((_, sig)) = t.sigs.iter().find(|(_, s)| s.name == f.name) else {
            cx.err(
                CODE,
                f.name_span,
                tr,
                yan_diag::message(
                    "E298.method",
                    &[("name", &f.name.to_string()), ("tr", &tr.to_string())],
                ),
            );
            continue;
        };
        if let Some((_, first)) = i.fns[..k].iter().find(|(_, g)| g.name == f.name) {
            cx.err(
                CODE,
                f.name_span,
                tr,
                yan_diag::message(
                    "E298.defined_second_time_2",
                    &[("name", &f.name.to_string())],
                ),
            );
            cx.label(
                first.name_span,
                &yan_diag::message("E298.label_first_defined", &[]),
            );
        } else if !derived::same_signature(&subst(sig, i, t, true), &subst(f, i, t, false)) {
            cx.err(
                CODE,
                f.name_span,
                tr,
                yan_diag::message(
                    "E298.does_signature_declares_2",
                    &[("name", &f.name.to_string()), ("tr", &tr.to_string())],
                ),
            );
            if local {
                let module = cx.module_of(&t.name);
                cx.label_in(
                    sig.name_span,
                    &yan_diag::message("E298.label_declared", &[]),
                    &module,
                );
            }
        } else if sig.unsafe_at.is_some() != f.unsafe_at.is_some() {
            let key = if sig.unsafe_at.is_some() {
                "E298.unsafe_method"
            } else {
                "E298.safe_method"
            };
            let msg = yan_diag::message(key, &[("name", f.name.as_str()), ("tr", tr.as_str())]);
            cx.err(CODE, f.name_span, tr, msg);
            if local {
                let module = cx.module_of(&t.name);
                cx.label_in(
                    sig.name_span,
                    &yan_diag::message("E298.label_declared", &[]),
                    &module,
                );
            }
        } else {
            let own = pres(f);
            let taken = (sig.body.iter().flat_map(|b| &b.contracts))
                .filter(|c| match c {
                    j::Contract::Pre(_) => own.is_empty(),
                    j::Contract::Post(_) => true,
                    _ => false,
                })
                .cloned()
                .collect();
            let given = match own.is_empty() {
                true => Vec::new(),
                false => pres(sig).into_iter().cloned().collect(),
            };
            let inherited = crate::bounds::Inherited {
                clauses: taken,
                given,
            };
            cx.inherited.insert(f.name_span, inherited);
            for e in crate::bounds::stricter(&own, &pres(sig)) {
                let msg = yan_diag::message("E622", &[("name", &f.name), ("tr", tr)]);
                cx.err("E622", e.span, tr, msg);
                if local {
                    let module = cx.module_of(&t.name);
                    cx.label_in(
                        sig.name_span,
                        &yan_diag::message("E298.label_declared", &[]),
                        &module,
                    );
                }
            }
        }
    }
    for (_, s) in &t.sigs {
        if s.body.is_none() && i.fns.iter().all(|(_, f)| f.name != s.name) {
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
            yan_diag::message(
                "E298.impl_does_define_2",
                &[
                    ("tr", &tr.to_string()),
                    ("missing", &missing.join(", ").to_string()),
                ],
            ),
        );
    }
    for (k, (n, _)) in i.assoc.iter().enumerate() {
        if !t.assoc.contains(n) {
            cx.err(
                CODE,
                at,
                tr,
                yan_diag::message(
                    "E298.associated_type",
                    &[("n", &n.to_string()), ("tr", &tr.to_string())],
                ),
            );
        } else if i.assoc[..k].iter().any(|(m, _)| m == n) {
            cx.err(
                CODE,
                at,
                tr,
                yan_diag::message("E298.associated_type_defined", &[("n", &n.to_string())]),
            );
        }
    }
    if let j::Type::Named { path, .. } = &i.for_ty
        && let [name] = path.as_slice()
    {
        // `Self` as an expression is the for-type with its arguments, as in a derived impl.
        let this = crate::attrfn::type_expr(&i.for_ty, at)
            .map_or(j::ExprKind::Name(name.clone()), |e| e.kind);
        for (_, s) in &t.sigs {
            if s.body.is_some() && i.fns.iter().all(|(_, f)| f.name != s.name) {
                let mut f = subst(s, i, t, true);
                derived::bind_self(&mut f, &this);
                i.fns.push((Vec::new(), f));
            }
        }
    }
}

/// `f` with the for-type for `Self` and the impl's types for the trait's associated types, so a
/// trait's signature and an impl's definition compare as written for the same type. A
/// signature `declared` in the trait also takes the impl's arguments for the trait's parameters.
fn subst(f: &j::FuncDef, i: &j::Impl, t: &j::Trait, declared: bool) -> j::FuncDef {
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
            [n] if declared && param(t, n).is_some() => {
                param(t, n).and_then(|k| i.args.get(k)).cloned()
            }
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

/// The position of `n` among the type parameters of `t`.
fn param(t: &j::Trait, n: &str) -> Option<usize> {
    t.tparams
        .iter()
        .position(|p| matches!(p, j::TParam::Type { name, .. } if name == n))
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
