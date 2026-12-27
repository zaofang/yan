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
    let mut blocks: HashMap<&str, Option<Vec<Method>>> = HashMap::new();
    for it in &m.items {
        if let j::ItemKind::Trait(t) = &it.kind
            && let Some(fns) = &t.derived
        {
            let methods = check(it, t, fns, cx).then(|| methods(t, fns));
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
            cx.derive_sites.insert((at, name.clone()));
            let limits: Vec<_> = it
                .decorators
                .iter()
                .filter(|d| d.path == ["limit"])
                .cloned()
                .collect();
            impls.push(impl_of(name, tparams, tr, at, fns.clone(), &limits));
        }
    }
    m.items.extend(impls);
    // A written impl reads `Self` by the same rule as a `derived` definition (RFC 0116 D1). An
    // impl with parameters binds it in its stage-0 expressions only, over its parameters, which
    // the run has in scope (#2320 item 1a); elsewhere `Self` stays the type.
    for it in &mut m.items {
        if let j::ItemKind::Impl(i) = &mut it.kind
            && let j::Type::Named { path, args } = &i.for_ty
            && let [name] = path.as_slice()
        {
            if args.is_empty() {
                let this = j::ExprKind::Name(name.clone());
                for (_, f) in &mut i.fns {
                    bind_self(f, &this);
                }
            } else if !i.tparams.is_empty()
                && let Ok(this) = crate::attrfn::type_expr(&i.for_ty, it.span)
            {
                for (_, f) in &mut i.fns {
                    tyapp::stage_exprs(f, &mut |n| {
                        if let Node::Expr(e) = n
                            && matches!(&e.kind, j::ExprKind::Name(n) if n == "Self")
                        {
                            e.kind = this.kind.clone();
                        }
                    });
                }
            }
        }
    }
}

/// Binds the expression `Self` in `f` to the type `name`.
/// A method with the attributes written on it (RFC 0111 D3).
type Method = (Vec<j::Decorator>, j::FuncDef);

pub(crate) fn bind_self(f: &mut j::FuncDef, this: &j::ExprKind) {
    tyapp::func(f, &mut |n| {
        if let Node::Expr(e) = n
            && matches!(&e.kind, j::ExprKind::Name(n) if n == "Self")
        {
            e.kind = this.clone();
        }
    });
}

thread_local! {
    /// The derives whose impls are being elaborated by the stage-0 runs this one is nested in.
    static ACTIVE: std::cell::RefCell<Vec<Site>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The derives a stage-0 run started now is inside: those of the runs it is nested in, and the
/// one whose impl is being elaborated here.
pub(crate) fn active(cx: &Cx) -> Vec<Site> {
    let mut sites = ACTIVE.with(|a| a.borrow().clone());
    sites.extend(cx.site.clone());
    sites
}

/// Runs `f` with `sites` as the derives the stage-0 runs below it are inside.
pub(crate) fn within<T>(sites: Vec<Site>, f: impl FnOnce() -> T) -> T {
    let saved = ACTIVE.with(|a| std::mem::replace(&mut *a.borrow_mut(), sites));
    let out = f();
    ACTIVE.with(|a| *a.borrow_mut() = saved);
    out
}

/// What a stage-0 run sees of the derives (RFC 0110 D1): every impl its items derive is made by
/// the run's own elaboration, except those of the derives in `active`, whose expansion this run
/// is inside. Their impls are stubs that stop the run when a method is called, which is the
/// cycle of D2.
pub(crate) fn strip(items: &mut Vec<j::Item>, active: &[Site]) {
    let blocks: HashMap<String, Vec<Method>> = items
        .iter()
        .filter_map(|it| match &it.kind {
            j::ItemKind::Trait(t) => t
                .derived
                .as_ref()
                .map(|fns| (t.name.clone(), methods(t, fns))),
            _ => None,
        })
        .collect();
    let mut stubs = Vec::new();
    for it in items.iter_mut() {
        let name = it.kind.name().to_owned();
        let tparams = crate::attrfn::tparams(it).to_vec();
        for d in it.decorators.iter_mut().filter(|d| d.path == ["derive"]) {
            let Some(args) = &mut d.args else { continue };
            args.retain(|a| {
                let j::ArgKind::Expr(j::Expr {
                    kind: j::ExprKind::Name(tr),
                    ..
                }) = &a.kind
                else {
                    return true;
                };
                let Some(fns) = blocks.get(tr) else {
                    return true;
                };
                if !active.contains(&(a.span, name.clone())) {
                    return true;
                }
                let mut fns = fns.clone();
                for (_, f) in &mut fns {
                    f.body = Some(j::Body {
                        doc: None,
                        contracts: Vec::new(),
                        stmts: vec![j::Stmt {
                            kind: j::StmtKind::Unreachable,
                            span: a.span,
                        }],
                    });
                }
                stubs.push(impl_of(&name, &tparams, tr, a.span, fns, &[]));
                false
            });
        }
        it.decorators
            .retain(|d| d.path != ["derive"] || d.args.as_ref().is_some_and(|a| !a.is_empty()));
    }
    items.extend(stubs);
}

/// The methods of a derived impl of `t`: the block's definitions and the defaults it leaves out.
fn methods(t: &j::Trait, fns: &[Method]) -> Vec<Method> {
    let defaults = t
        .sigs
        .iter()
        .filter(|(_, f)| f.body.is_some() && fns.iter().all(|(_, d)| d.name != f.name))
        .map(|(_, f)| (Vec::new(), f.clone()));
    fns.iter().cloned().chain(defaults).collect()
}

/// The impl of `tr` for the type `name`, with `Self` bound; `limits` are the stage-0 limits of
/// the deriving type (D4).
/// The impl of `tr` for the type `name`, over the type's own parameters (R1183).
fn impl_of(
    name: &str,
    tparams: &[j::TParam],
    tr: &str,
    at: Span,
    mut fns: Vec<Method>,
    limits: &[j::Decorator],
) -> j::Item {
    let for_ty = j::Type::Named {
        path: vec![name.to_owned()],
        args: tparams
            .iter()
            .map(|p| match p {
                j::TParam::Type { name, .. } | j::TParam::Value { name, .. } => {
                    j::TArg::Type(j::Type::bare(name))
                }
            })
            .collect(),
    };
    let this = crate::attrfn::type_expr(&for_ty, at)
        .map_or(j::ExprKind::Name(name.to_owned()), |e| e.kind);
    for (_, f) in &mut fns {
        bind_self(f, &this);
    }
    j::Item {
        decorators: limits.to_vec(),
        vis: j::Vis::Private,
        kind: j::ItemKind::Impl(j::Impl {
            unsafe_: false,
            tparams: tparams.to_vec(),
            trait_: vec![tr.to_owned()],
            args: Vec::new(),
            for_ty,
            assoc: Vec::new(),
            fns,
            subs: Vec::new(),
        }),
        span: at,
        name_span: at,
    }
}

/// D2, at the trait: every required method defined once, each definition a method of the trait
/// with its signature, and no associated type.
fn check(it: &j::Item, t: &j::Trait, fns: &[Method], cx: &mut Cx) -> bool {
    let before = cx.diags.len();
    let name = &t.name;
    crate::method_attrs::check(fns, name, true, cx);
    for (decs, _) in fns {
        for d in decs.iter().filter(|d| d.path == ["expect"]) {
            let code = d
                .args
                .as_deref()
                .unwrap_or_default()
                .first()
                .and_then(crate::decorators::code_of);
            if let Some(code) = code {
                cx.derived_expects
                    .insert(d.span, (name.to_string(), code.to_owned(), 0));
            }
        }
    }
    if !t.assoc.is_empty() {
        cx.err(
            CODE,
            it.name_span,
            name,
            yan_diag::message("E293", &[("name", &name.to_string())]),
        );
    }
    for (k, (_, f)) in fns.iter().enumerate() {
        let m = &f.name;
        let Some((_, sig)) = t.sigs.iter().find(|(_, s)| s.name == *m) else {
            cx.err(
                CODE,
                f.name_span,
                name,
                yan_diag::message(
                    "E293.derived_defines_which",
                    &[("m", &m.to_string()), ("name", &name.to_string())],
                ),
            );
            continue;
        };
        if let Some((_, first)) = fns[..k].iter().find(|(_, g)| g.name == *m) {
            cx.err(
                CODE,
                f.name_span,
                name,
                yan_diag::message("E293.derived_defines_second", &[("m", &m.to_string())]),
            );
            cx.label(
                first.name_span,
                &yan_diag::message("E293.label_first_defined", &[]),
            );
        } else if !same_signature(sig, f) {
            cx.err(
                CODE,
                f.name_span,
                name,
                yan_diag::message(
                    "E293.derived_does_signature",
                    &[("m", &m.to_string()), ("name", &name.to_string())],
                ),
            );
            cx.label(
                sig.name_span,
                &yan_diag::message("E293.label_declared", &[]),
            );
        }
    }
    for (_, s) in &t.sigs {
        if s.body.is_none() && fns.iter().all(|(_, f)| f.name != s.name) {
            cx.err(
                CODE,
                it.name_span,
                name,
                yan_diag::message(
                    "E293.derived_block_does",
                    &[("name", &name.to_string()), ("name2", &s.name.to_string())],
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
    params(a) == params(b) && result(a) == result(b) && a.uses == b.uses
}

/// The result of `f`, with no result and `-> None` the same unit result: a Yan definition writes
/// none where a Yan Agent declaration, as in the std sources, writes `-> None` (#2668).
fn result(f: &j::FuncDef) -> Option<j::RetType> {
    let r = f.ret.clone()?;
    let unit = matches!(r.ty, None | Some(j::Type::None));
    if unit && r.fail.is_empty() && r.from.is_empty() {
        return None;
    }
    Some(j::RetType {
        ty: if unit { None } else { r.ty },
        ..r
    })
}

const CODE: &str = "E293";
const CYCLE: &str = "E339";

/// The derive whose stub impl stopped a stage-0 run: the panic is the stub's `unreachable`, at
/// the derive's span.
pub(crate) fn cycle<'a>(p: &yan_interp::Panic, active: &'a [Site]) -> Option<&'a Site> {
    if p.kind != "unreachable" {
        return None;
    }
    active
        .iter()
        .find(|(span, _)| p.trace.iter().any(|f| f.at == *span))
}

/// D2: reported at the derive, with the stage-0 call that reached it as the label.
pub(crate) fn report_cycle(derive: Span, ty: &str, from: Span, callee: &str, cx: &mut Cx) {
    let tr = cx.text(derive).to_owned();
    cx.err(
        CYCLE,
        derive,
        ty,
        yan_diag::message("E339", &[("tr", &tr.to_string()), ("callee", callee)]),
    );
    cx.label(
        from,
        &yan_diag::message("E339.label_reached_from_here", &[]),
    );
}

/// A cycle found while a nested run elaborated a derived impl belongs to the run that asked.
pub(crate) fn relay_cycles(errors: &[yan_diag::Diagnostic], cx: &mut Cx) {
    for d in errors.iter().filter(|d| d.code == CYCLE) {
        if !cx.diags.contains(d) {
            cx.diags.push(d.clone());
        }
    }
}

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
            let span = cx.diags[i].span;
            let here = !span.is_pulled() && !in_other_unit_module(&cx.links, span, ty);
            let d = &mut cx.diags[i];
            if here {
                d.labels.push(yan_diag::Label::new(
                    d.span,
                    yan_diag::message("derived.derived_block", &[]),
                ));
            }
            d.span = ty;
            d.quote = quote;
            cx.field_sites.insert(ty);
        }
    }
}

/// Whether `span` is in another module's text than `at`, in a unit (RFC 0187 D3): such a block
/// has no position in the file the derive is in, as a copied one has none.
fn in_other_unit_module(links: &crate::package::Linked, span: Span, at: Span) -> bool {
    let module = |s: Span| links.unit_module(s.line).map(|u| u.offset);
    !links.unit.is_empty() && module(span) != module(at)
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
            if !d.span.is_pulled() && !in_other_unit_module(&cx.links, d.span, at) {
                d.labels.push(yan_diag::Label::new(
                    d.span,
                    yan_diag::message("derived.derived_block", &[]),
                ));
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

/// RFC 0127: an `@expect` on a method of a `derived` block that suppressed nothing in any impl the
/// block produced is W810, at the attribute.
pub(crate) fn unmet_expects(cx: &mut Cx) {
    let unmet: Vec<_> = cx
        .derived_expects
        .iter()
        .filter(|(_, (_, _, n))| *n == 0)
        .map(|(at, (tr, code, _))| (*at, tr.clone(), code.clone()))
        .collect();
    for (at, tr, code) in unmet {
        cx.warn(
            "W810",
            at,
            &tr,
            yan_diag::message("W810", &[("code", &code)]),
        );
    }
}
