//! `derived` blocks of user traits (10.4, RFC 0106). A block is checked once, at its trait (D2).
//! Each `@derive(Tr)` of a trait that has one, written or added by `derived_impl`, becomes the
//! impl of `Tr` for the type: the block's definitions with `Self` bound, plus the trait's
//! defaults for the methods the block leaves out (D3). The impl joins the module of the type and
//! is elaborated like a written one, so its stage-0 forms run once per deriving type with that
//! module's access (D4, D5). What elaboration reports inside it moves to the `@derive` argument.

use std::collections::HashMap;

use yan_diag::Span;
use yan_hir as j;

use crate::Cx;
use crate::tyapp::{self, Node};

/// A derive whose impl this pass made: the span of its `@derive` argument, or of the attribute
/// application whose `derived_impl` asked for it, and the deriving type.
pub(crate) type Site = (Span, String);

/// The trait each `@derive` argument of `it` names, with the argument's span.
pub(crate) fn args(it: &j::Item) -> impl Iterator<Item = (&str, Span)> {
    it.decorators
        .iter()
        .filter(|d| d.path == ["derive"])
        .flat_map(|d| d.args.as_deref().unwrap_or_default())
        .filter_map(|a| match &a.kind {
            j::ArgKind::Expr(j::Expr {
                kind: j::ExprKind::Name(t),
                ..
            }) => Some((t.as_str(), a.span)),
            _ => None,
        })
}

/// Checks each `derived` block of `m` and appends the impl of every derive of a trait with one.
pub(crate) fn expand(m: &mut j::Module, cx: &mut Cx) {
    // `None` for a block that is malformed: it was reported at the trait and derives nothing.
    let mut blocks: HashMap<&str, Option<Vec<j::FuncDef>>> = HashMap::new();
    for it in &m.items {
        if let j::ItemKind::Trait(t) = &it.kind
            && let Some(fns) = &t.derived
        {
            let defaults = t
                .sigs
                .iter()
                .map(|(_, f)| f)
                .filter(|f| f.body.is_some() && fns.iter().all(|d| d.name != f.name));
            let methods =
                check(it, t, fns, cx).then(|| fns.iter().chain(defaults).cloned().collect());
            blocks.insert(&t.name, methods);
        }
    }
    let mut impls = Vec::new();
    for it in &m.items {
        let (name, tparams) = match &it.kind {
            j::ItemKind::Record(r) => (&r.name, &r.tparams),
            j::ItemKind::Type(t) => (&t.name, &t.tparams),
            _ => continue,
        };
        for (tr, at) in args(it) {
            let Some(Some(fns)) = blocks.get(tr) else {
                continue;
            };
            if !tparams.is_empty() {
                cx.err(
                    "E017",
                    at,
                    name,
                    crate::unsupported_message(
                        "an impl for a generic type, which this derive needs",
                    ),
                );
                continue;
            }
            let mut fns = fns.clone();
            for f in &mut fns {
                bind_self(f, name);
            }
            cx.derive_sites.insert((at, name.clone()));
            impls.push(j::Item {
                // The stage-0 limits are the deriving type's (D4).
                decorators: it
                    .decorators
                    .iter()
                    .filter(|d| d.path == ["limit"])
                    .cloned()
                    .collect(),
                vis: j::Vis::Private,
                kind: j::ItemKind::Impl(j::Impl {
                    trait_: vec![tr.to_owned()],
                    args: Vec::new(),
                    for_ty: j::Type::bare(name),
                    assoc: Vec::new(),
                    fns,
                    subs: Vec::new(),
                    header: false,
                }),
                span: at,
                name_span: at,
            });
        }
    }
    m.items.extend(impls);
    // A written impl reads `Self` by the same rule as a `derived` definition (RFC 0116 D1).
    for it in &mut m.items {
        if let j::ItemKind::Impl(i) = &mut it.kind
            && let j::Type::Named { path, args } = &i.for_ty
            && let ([name], []) = (path.as_slice(), args.as_slice())
        {
            let name = name.clone();
            for f in &mut i.fns {
                bind_self(f, &name);
            }
        }
    }
}

/// Binds the expression `Self` in `f` to the type `name`.
pub(crate) fn bind_self(f: &mut j::FuncDef, name: &str) {
    tyapp::func(f, &mut |n| {
        if let Node::Expr(e) = n
            && matches!(&e.kind, j::ExprKind::Name(n) if n == "Self")
        {
            e.kind = j::ExprKind::Name(name.to_owned());
        }
    });
}

/// Takes the `derived` blocks and their derives out of the items of a stage-0 run: a block's own
/// stage-0 forms would start that run again, so stage-0 code does not see these impls.
pub(crate) fn strip(items: &mut [j::Item]) {
    let mut blocks = Vec::new();
    for it in items.iter_mut() {
        if let j::ItemKind::Trait(t) = &mut it.kind
            && t.derived.take().is_some()
        {
            blocks.push(t.name.clone());
        }
    }
    for d in items.iter_mut().flat_map(|it| &mut it.decorators) {
        if d.path == ["derive"]
            && let Some(args) = &mut d.args
        {
            args.retain(|a| {
                !matches!(&a.kind, j::ArgKind::Expr(j::Expr { kind: j::ExprKind::Name(t), .. })
                    if blocks.contains(t))
            });
        }
    }
    for it in items {
        it.decorators
            .retain(|d| d.path != ["derive"] || d.args.as_ref().is_some_and(|a| !a.is_empty()));
    }
}

/// D2, at the trait: every required method defined once, each definition a method of the trait
/// with its signature, and no associated type.
fn check(it: &j::Item, t: &j::Trait, fns: &[j::FuncDef], cx: &mut Cx) -> bool {
    let before = cx.diags.len();
    let name = &t.name;
    if !t.assoc.is_empty() {
        cx.err(
            CODE,
            it.name_span,
            name,
            format!("`{name}` has an associated type, so it cannot have a `derived` block"),
        );
    }
    for (k, f) in fns.iter().enumerate() {
        let m = &f.name;
        let Some((_, sig)) = t.sigs.iter().find(|(_, s)| s.name == *m) else {
            cx.err(
                CODE,
                f.name_span,
                name,
                format!("`derived` defines `{m}`, which is not a method of `{name}`"),
            );
            continue;
        };
        if let Some(first) = fns[..k].iter().find(|g| g.name == *m) {
            cx.err(
                CODE,
                f.name_span,
                name,
                format!("`derived` defines `{m}` a second time"),
            );
            cx.label(first.name_span, "first defined");
        } else if !same_signature(sig, f) {
            cx.err(
                CODE,
                f.name_span,
                name,
                format!("`{m}` in `derived` does not have the signature `{name}` declares for it"),
            );
            cx.label(sig.name_span, "declared");
        }
    }
    for (_, s) in &t.sigs {
        if s.body.is_none() && fns.iter().all(|f| f.name != s.name) {
            cx.err(
                CODE,
                it.name_span,
                name,
                format!(
                    "the `derived` block of `{name}` does not define `{}`, a method with no default",
                    s.name
                ),
            );
        }
    }
    cx.diags.len() == before
}

/// Whether two definitions of one method agree on what a caller sees.
pub(crate) fn same_signature(a: &j::FuncDef, b: &j::FuncDef) -> bool {
    let params = |f: &j::FuncDef| -> Vec<_> {
        f.params
            .iter()
            .filter_map(|p| match p {
                j::Param::Value { conv, name, ty, .. } => Some((*conv, name.clone(), ty.clone())),
                j::Param::Pack { name, ty } => Some((None, name.clone(), ty.clone())),
                j::Param::Slash => None,
            })
            .collect()
    };
    params(a) == params(b) && a.ret == b.ret && a.uses == b.uses
}

const CODE: &str = "E293";

/// The derive `it` is the impl of, when this pass made it.
pub(crate) fn site(it: &j::Item, cx: &Cx) -> Option<Site> {
    let j::ItemKind::Impl(i) = &it.kind else {
        return None;
    };
    let j::Type::Named { path, .. } = &i.for_ty else {
        return None;
    };
    let site = (it.span, path.join("."));
    cx.derive_sites.contains(&site).then_some(site)
}

/// R1184: what an unrolled iteration reports that not every iteration reports comes from that
/// field's type, so it is reported at the field's type annotation. What every iteration reports
/// is the body's own mistake and stays for `resite`. The ranges are each iteration's diagnostics.
pub(crate) fn at_fields(rounds: &[(Option<Span>, std::ops::Range<usize>)], cx: &mut Cx) {
    if cx.site.is_none() || rounds.len() < 2 {
        return;
    }
    let key = |d: &yan_diag::Diagnostic| (d.code.clone(), d.message.clone(), d.span);
    let keys: Vec<Vec<_>> = rounds
        .iter()
        .map(|(_, r)| cx.diags[r.clone()].iter().map(key).collect())
        .collect();
    for (k, (ty, range)) in rounds.iter().enumerate() {
        let Some(ty) = *ty else { continue };
        for (n, i) in range.clone().enumerate() {
            if keys.iter().all(|ks| ks.contains(&keys[k][n])) {
                continue;
            }
            let quote = cx.text(ty).to_owned();
            let d = &mut cx.diags[i];
            if d.span.line < crate::package::PULLED {
                d.labels.push(yan_diag::Label {
                    span: d.span,
                    text: "in the `derived` block".into(),
                });
            }
            d.span = ty;
            d.quote = quote;
            cx.field_sites.insert(ty);
        }
    }
}

/// D4: each diagnostic from `start` on was found in the impl of the derive being elaborated, so
/// it is reported at the derive, with where in the `derived` block it arose as a label.
pub(crate) fn resite(start: usize, cx: &mut Cx) {
    let Some((at, _)) = cx.site.clone() else {
        return;
    };
    let quote = cx.text(at).to_owned();
    for d in &mut cx.diags[start..] {
        if d.span != at && !cx.field_sites.contains(&d.span) {
            // A block of another module has no position in this file.
            if d.span.line < crate::package::PULLED {
                d.labels.push(yan_diag::Label {
                    span: d.span,
                    text: "in the `derived` block".into(),
                });
            }
            d.span = at;
            d.quote = quote.clone();
        }
    }
    // An unrolled `#for` reports one mistake once per field.
    let mut k = start;
    while k < cx.diags.len() {
        if cx.diags[start..k].contains(&cx.diags[k]) {
            cx.diags.remove(k);
        } else {
            k += 1;
        }
    }
}
