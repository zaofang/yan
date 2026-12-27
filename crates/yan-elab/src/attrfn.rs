//! Attribute functions (10.4, RFC 0104): `@f(args)` on a declaration, where `f` is a function
//! marked `@attribute`, of this module or, as `@m.f`, of another (the package linker copies it in
//! under that name). Each application runs once at stage 0 on the declaration as written; the
//! items it returns join the declaration's module and are checked like written ones. An
//! application on a declaration copied from another module runs here too, so what it adds exists
//! where the copy does, under that module's name.

use std::collections::HashSet;

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;
use yan_interp::{DeclOut, Stage0};

use crate::package::{PULLED, is_attribute};
use crate::{Cx, R, decorators, reify, unsupported};

/// The built-in attributes of the 10.6 table: a reified type an attribute function returns may
/// carry none of them (E266).
const BUILTIN: &[&str] = &[
    "access",
    "attribute",
    "capability",
    "cold",
    "constant_time",
    "deny",
    "deprecated",
    "derivative",
    "derive",
    "expect",
    "explore",
    "export",
    "fast_math",
    "forbid",
    "inline",
    "layout",
    "limit",
    "linear",
    "non_exhaustive",
    "output_only",
    "preview",
    "prove",
    "reentrant",
    "replay",
    "shared",
    "since",
    "splittable",
    "unordered",
    "vectorize",
    "weak",
    "wire",
];

fn named(t: &j::Type, name: &str) -> bool {
    matches!(t, j::Type::Named { path, args } if args.is_empty()
        && path.last().is_some_and(|p| p == name))
}

/// D2: `Fn(DeclInfo, ...) -> list[Decl]`.
fn well_typed(f: &j::FuncDef) -> bool {
    let first =
        matches!(f.params.first(), Some(j::Param::Value { ty, .. }) if named(ty, "DeclInfo"));
    let ret = matches!(
        f.ret.as_ref().and_then(|r| r.ty.as_ref()),
        Some(j::Type::Named { path, args })
            if path.last().is_some_and(|p| p == "list" || p == "List")
                && matches!(args.as_slice(), [j::TArg::Type(t)] if named(t, "Decl"))
    );
    first && ret && f.tparams.is_empty()
}

/// D6: Yan Agent applies attribute functions but does not define one (14, L5). A copy of the
/// package is judged by its own module's surface and named as there (RFC 0187 D2); std's are not
/// the package's.
pub(crate) fn surface(m: &j::Module, cx: &mut Cx) {
    let own = cx.module_options();
    for it in m.items.iter().filter(|it| is_attribute(it)) {
        if cx.links.item_options(it, own).yn || cx.links.is_std(it.kind.name()) {
            continue;
        }
        let name = written(it, !cx.links.unit.is_empty()).1;
        cx.err(
            "E283",
            it.name_span,
            it.kind.name(),
            yan_diag::message("E283", &[("name", name)]),
        );
    }
}

pub(crate) fn expr(kind: j::ExprKind, span: Span) -> j::Expr {
    j::Expr {
        kind,
        span,
        paren: false,
    }
}

pub(crate) fn text(s: &str, span: Span) -> j::Expr {
    expr(
        j::ExprKind::Lit(j::Lit::Str {
            prefix: String::new(),
            value: s.to_owned(),
        }),
        span,
    )
}

pub(crate) fn field(name: &str, value: j::Expr) -> j::Arg {
    j::Arg {
        name: Some(name.into()),
        span: value.span,
        kind: j::ArgKind::Expr(value),
    }
}

pub(crate) fn construct(what: j::Expr, fields: Vec<j::Arg>, span: Span) -> j::Expr {
    expr(j::ExprKind::Call(Box::new(what), fields), span)
}

/// The `std.meta.Vis` of a declared level.
pub(crate) fn vis_expr(vis: j::Vis, span: Span) -> j::Expr {
    let v = match vis {
        j::Vis::Private => "Private",
        j::Vis::Pkg => "Pkg",
        j::Vis::Pub => "Pub",
    };
    let head = expr(j::ExprKind::Name("Vis".into()), span);
    construct(
        expr(j::ExprKind::Attr(Box::new(head), v.into(), span), span),
        Vec::new(),
        span,
    )
}

/// The `DeclInfo` of a declaration (RFC 0104 D1): what an attribute function receives and what
/// a module lists (RFC 0105 D2).
pub(crate) fn decl_info(
    name: &str,
    module: &str,
    subject: j::Expr,
    vis: j::Vis,
    span: Span,
) -> j::Expr {
    construct(
        expr(j::ExprKind::Name("DeclInfo".into()), span),
        vec![
            field("name", text(name, span)),
            field("module", text(module, span)),
            field("subject", subject),
            field("vis", vis_expr(vis, span)),
        ],
        span,
    )
}

/// The `Subject` of a constant of type `ty`.
pub(crate) fn const_subject(ty: &j::Type, span: Span) -> R<j::Expr> {
    let head = expr(j::ExprKind::Name("Subject".into()), span);
    Ok(construct(
        expr(
            j::ExprKind::Attr(Box::new(head), "Const".into(), span),
            span,
        ),
        vec![field("ty", type_expr(ty, span)?)],
        span,
    ))
}

/// A type as the expression that denotes its handle at stage 0.
pub(crate) fn type_expr(t: &j::Type, span: Span) -> R<j::Expr> {
    let index = |head: &str, mut xs: Vec<j::Expr>| {
        let head = expr(j::ExprKind::Name(head.to_owned()), span);
        match xs.len() {
            0 => head,
            1 => expr(
                j::ExprKind::Index(Box::new(head), Box::new(xs.remove(0))),
                span,
            ),
            _ => expr(
                j::ExprKind::Index(Box::new(head), Box::new(expr(j::ExprKind::Tuple(xs), span))),
                span,
            ),
        }
    };
    match t {
        j::Type::Named { path, args } => {
            let mut xs = Vec::new();
            for a in args {
                match a {
                    j::TArg::Type(t) => xs.push(type_expr(t, span)?),
                    _ => {
                        return unsupported(yan_diag::message(
                            "E017.attribute_function_function",
                            &[],
                        ));
                    }
                }
            }
            Ok(index(&path.join("."), xs))
        }
        // `Callable[[params], ret]`, the form `Lower::type_expr` reads as a callable type.
        j::Type::Callable {
            params,
            ret,
            fail,
            uses,
            ..
        } if fail.is_empty() && uses.is_empty() => {
            let ps = params
                .iter()
                .map(|p| type_expr(p, span))
                .collect::<R<Vec<_>>>()?;
            Ok(index(
                "Callable",
                vec![expr(j::ExprKind::List(ps), span), type_expr(ret, span)?],
            ))
        }
        j::Type::None => Ok(expr(j::ExprKind::Name("unit".into()), span)),
        _ => unsupported(yan_diag::message("E017.attribute_function_function", &[])),
    }
}

/// The type parameters a type declaration's `Subject` is written over.
pub(crate) fn tparams(it: &j::Item) -> &[j::TParam] {
    match &it.kind {
        j::ItemKind::Record(r) => &r.tparams,
        j::ItemKind::Type(t) => &t.tparams,
        j::ItemKind::Trait(t) => &t.tparams,
        _ => &[],
    }
}

/// D1: the `Subject` of the declaration, or none when its kind takes no attribute function.
pub(crate) fn subject(it: &j::Item, span: Span) -> R<Option<j::Expr>> {
    let variant = |v: &str| {
        expr(
            j::ExprKind::Attr(
                Box::new(expr(j::ExprKind::Name("Subject".into()), span)),
                v.into(),
                span,
            ),
            span,
        )
    };
    // A generic declaration is its own parameters' instance: `Pair[T]` for `Pair[T]`.
    let ty = |name: &str, ps: &[j::TParam]| {
        let mut args = Vec::new();
        for p in ps {
            let (j::TParam::Type { name, .. } | j::TParam::Value { name, .. }) = p;
            args.push(expr(j::ExprKind::Name(name.clone()), span));
        }
        let head = expr(j::ExprKind::Name(name.to_owned()), span);
        let handle = match args.len() {
            0 => head,
            1 => expr(
                j::ExprKind::Index(Box::new(head), Box::new(args.remove(0))),
                span,
            ),
            _ => expr(
                j::ExprKind::Index(
                    Box::new(head),
                    Box::new(expr(j::ExprKind::Tuple(args), span)),
                ),
                span,
            ),
        };
        Ok(Some(construct(
            variant("Type"),
            vec![field("ty", handle)],
            span,
        )))
    };
    match &it.kind {
        j::ItemKind::Record(r) => ty(&r.name, &r.tparams),
        j::ItemKind::Type(t) if matches!(t.rhs, j::TypeRhs::Sum(_) | j::TypeRhs::Newtype(_)) => {
            ty(&t.name, &t.tparams)
        }
        j::ItemKind::Trait(t) => ty(&t.name, &t.tparams),
        j::ItemKind::Func(f) => {
            if !f.tparams.is_empty() {
                return unsupported(yan_diag::message("E017.attribute_function_generic", &[]));
            }
            let mut params = Vec::new();
            for p in &f.params {
                match p {
                    j::Param::Value { ty, .. } => params.push(type_expr(ty, span)?),
                    // `/` marks the parameters before it; it is not one.
                    j::Param::Slash => {}
                    j::Param::Pack { .. } => {
                        return unsupported(yan_diag::message(
                            "E017.attribute_function_function_2",
                            &[],
                        ));
                    }
                }
            }
            let ret = match f.ret.as_ref().and_then(|r| r.ty.as_ref()) {
                Some(t) => type_expr(t, span)?,
                None => expr(j::ExprKind::Name("unit".into()), span),
            };
            let fails = f
                .ret
                .iter()
                .flat_map(|r| &r.fail)
                .map(|t| type_expr(t, span))
                .collect::<R<Vec<_>>>()?;
            let uses = match &f.uses {
                Some(j::Uses::Caps(cs)) => {
                    cs.iter().map(|c| text(&c.path.join("."), span)).collect()
                }
                _ => Vec::new(),
            };
            let list = |xs| expr(j::ExprKind::List(xs), span);
            let sig = construct(
                expr(j::ExprKind::Name("FnInfo".into()), span),
                vec![
                    field("params", list(params)),
                    field("ret", ret),
                    field("fails", list(fails)),
                    field("uses", list(uses)),
                ],
                span,
            );
            Ok(Some(construct(
                variant("Fn"),
                vec![field("sig", sig)],
                span,
            )))
        }
        _ => Ok(None),
    }
}

/// A materialized value as the expression that writes it.
fn value_expr(v: &y::ConstVal, span: Span) -> R<j::Expr> {
    use y::{ConstVal as C, Literal as L};
    let lit = |l| expr(j::ExprKind::Lit(l), span);
    let signed = |s: &str, make: fn(String) -> j::Lit| match s.strip_prefix('-') {
        Some(abs) => expr(
            j::ExprKind::Unary("-", Box::new(lit(make(abs.to_owned())))),
            span,
        ),
        None => lit(make(s.to_owned())),
    };
    let all = |xs: &[C]| {
        xs.iter()
            .map(|x| value_expr(x, span))
            .collect::<R<Vec<_>>>()
    };
    Ok(match v {
        C::Lit(L::Int(s)) => signed(s, j::Lit::Int),
        C::Lit(L::Float(s)) => signed(s, j::Lit::Float),
        C::Lit(L::Str(s)) => text(s, span),
        C::Lit(L::Char(c)) => lit(j::Lit::Char(*c)),
        C::Lit(L::Bool(b)) => lit(j::Lit::Bool(*b)),
        C::List(xs) => expr(j::ExprKind::List(all(xs)?), span),
        C::Tuple(xs) => expr(j::ExprKind::Tuple(all(xs)?), span),
        C::Path { path, fields } => {
            let head = expr(j::ExprKind::Name(path.join(".")), span);
            match fields {
                None => head,
                Some(fs) => {
                    let mut args = Vec::new();
                    for (n, x) in fs {
                        args.push(field(n, value_expr(x, span)?));
                    }
                    construct(head, args, span)
                }
            }
        }
        C::Lit(L::Unit) | C::Call(..) => {
            return unsupported(yan_diag::message("E017.const_item_value", &[]));
        }
    })
}

/// The module a copied declaration is from, and its name there; the linker names the copy
/// `module.name`. In a `unit` every declaration is a copy (RFC 0187 D3).
pub(crate) fn written(it: &j::Item, unit: bool) -> (Option<&str>, &str) {
    let name = it.kind.name();
    match name.rsplit_once('.') {
        Some((module, n)) if it.span.line >= PULLED || unit => (Some(module), n),
        _ => (None, name),
    }
}

fn rename_types(t: &mut j::Type, made: &HashSet<String>, module: &str) {
    if let j::Type::Named { path, args } = t {
        if let [n] = path.as_slice()
            && made.contains(n)
        {
            *path = vec![format!("{module}.{n}")];
        }
        for a in args {
            if let j::TArg::Type(t) = a {
                rename_types(t, made, module);
            }
        }
    }
}

/// What an application on a declaration copied from `module` adds, under that module's name.
fn qualify(a: &mut Added, module: &str) {
    let made: HashSet<String> = a.items.iter().map(|i| i.kind.name().to_owned()).collect();
    let q = |n: &mut String| *n = format!("{module}.{n}");
    for it in &mut a.items {
        match &mut it.kind {
            j::ItemKind::Record(r) => {
                q(&mut r.name);
                for f in &mut r.fields {
                    rename_types(&mut f.ty, &made, module);
                }
            }
            j::ItemKind::Type(t) => {
                q(&mut t.name);
                if let j::TypeRhs::Sum(vs) = &mut t.rhs {
                    for f in vs.iter_mut().flat_map(|v| &mut v.fields) {
                        rename_types(&mut f.ty, &made, module);
                    }
                }
            }
            j::ItemKind::Const { name, ty, .. } => {
                q(name);
                rename_types(ty, &made, module);
            }
            _ => {}
        }
    }
    for (ty, _) in &mut a.derives {
        if made.contains(ty) {
            q(ty);
        }
    }
}

/// Record what `a`, added by an application in `module`, a module items are copied from or one
/// of a unit's, adds that the module's items write bare (RFC 0187 D2): its own root names it so,
/// and the link is made again with it as one of the module's names.
fn added_bare(a: &Added, module: &str, links: &crate::package::Linked) {
    let prefix = format!("{module}.");
    for it in &a.items {
        if let Some(n) = it.kind.name().strip_prefix(&prefix)
            && links.bare.contains(&(module.to_owned(), n.to_owned()))
        {
            let mut added = links.added.borrow_mut();
            added
                .entry(module.to_owned())
                .or_default()
                .insert(n.to_owned());
        }
    }
}

fn strip(it: &mut j::Item, fns: &HashSet<String>) {
    it.decorators
        .retain(|d| !matches!(d.path.as_slice(), [n] if fns.contains(n)));
}

fn derives(it: &j::Item, tr: &str) -> bool {
    it.decorators
        .iter()
        .filter(|d| d.path == ["derive"])
        .flat_map(|d| d.args.iter().flatten())
        .any(|a| matches!(&a.kind, j::ArgKind::Expr(e) if e.kind == j::ExprKind::Name(tr.into())))
}

/// What one application adds: new items, and derives on the declaration or on a type it made.
#[derive(Default)]
struct Added {
    items: Vec<j::Item>,
    derives: Vec<(String, String)>,
    /// The application.
    at: Span,
}

/// Check the `Decl`s of the application of `f` at `span` on `from` (D5) and give what they add.
/// Each E266 and E265 is reported here; an application with one adds nothing.
fn check(
    m: &j::Module,
    from: &j::Item,
    f: &str,
    span: Span,
    decls: Vec<DeclOut>,
    fns: &HashSet<String>,
    cx: &mut Cx,
) -> R<Option<Added>> {
    let (module, target) = written(from, !cx.links.unit.is_empty());
    let (qualified, target) = (from.kind.name(), target.to_owned());
    let is_type = !matches!(from.kind, j::ItemKind::Func(_));
    let before = cx.diags.len();
    let mut out = Added {
        at: span,
        ..Added::default()
    };
    let e266 = |cx: &mut Cx, why: String| {
        cx.err(
            "E266",
            span,
            &target,
            yan_diag::message("E266", &[("f", f), ("why", &why)]),
        );
    };
    for d in decls {
        match d {
            DeclOut::Forged => e266(cx, yan_diag::message("attrfn.returned_decl_std", &[])),
            DeclOut::Type(r) => {
                for d in &r.decls {
                    if let Some(a) = d
                        .attrs
                        .iter()
                        .find(|a| BUILTIN.contains(&a.name.as_str()) || fns.contains(&a.name))
                    {
                        let what = if fns.contains(&a.name) {
                            &yan_diag::message("attrfn.attribute_function", &[])
                        } else {
                            &yan_diag::message("attrfn.built_attribute", &[])
                        };
                        e266(
                            cx,
                            yan_diag::message(
                                "attrfn.returned_type_carrying",
                                &[("name", &a.name.to_string()), ("what", &what.to_string())],
                            ),
                        );
                        continue;
                    }
                    let it = reify::hir_item(d, from)?;
                    if !out.items.contains(&it) {
                        out.items.push(it);
                    }
                }
            }
            DeclOut::Const { name, ty, value } => match value {
                Err(what) => cx.err(
                    "E262",
                    span,
                    &target,
                    yan_diag::message("E262", &[("name", &name), ("what", what)]),
                ),
                Ok(v) => out.items.push(j::Item {
                    decorators: Vec::new(),
                    vis: from.vis,
                    kind: j::ItemKind::Const {
                        name,
                        ty: reify::core_type(&ty)?,
                        value: expr(j::ExprKind::Stage(Box::new(value_expr(&v, span)?)), span),
                    },
                    span,
                    name_span: from.name_span,
                }),
            },
            DeclOut::Impl { tr, ty } => {
                let (y::Type::Named(tr), y::Type::Named(ty)) = (&tr, &ty) else {
                    e266(cx, yan_diag::message("attrfn.returned_derived_impl", &[]));
                    continue;
                };
                out.derives.push((ty.path.join("."), tr.path.join(".")));
            }
        }
    }
    let made: HashSet<String> = out.items.iter().flat_map(reify::names).collect();
    if made.contains(&target) {
        e266(
            cx,
            yan_diag::message(
                "attrfn.returned_item_named",
                &[("target", &target.to_string())],
            ),
        );
    }
    for (ty, tr) in &out.derives {
        if !(made.contains(ty) || is_type && ty == qualified) {
            e266(
                cx,
                yan_diag::message(
                    "attrfn.returned_impl_which",
                    &[
                        ("tr", &tr.to_string()),
                        ("ty", &ty.to_string()),
                        ("target", &target.to_string()),
                    ],
                ),
            );
        }
    }
    let taken: HashSet<String> = m.items.iter().flat_map(reify::names).collect();
    let mut seen = HashSet::new();
    for n in out.items.iter().flat_map(reify::names) {
        // A variant is a wire tag and keeps its bare name in every module.
        let there = match module {
            Some(module) if out.items.iter().any(|i| i.kind.name() == n) => {
                format!("{module}.{n}")
            }
            _ => n.clone(),
        };
        if n != target && (taken.contains(&there) || !seen.insert(n.clone())) {
            cx.err(
                "E265",
                span,
                &target,
                yan_diag::message("E265", &[("f", f), ("n", &n)]),
            );
        }
    }
    let ok = cx.diags.len() == before;
    if let Some(module) = module {
        qualify(&mut out, module);
        added_bare(&out, module, &cx.links);
        // D4: what an application adds has its declaration's visibility.
        // A name written in the module being elaborated, or in a unit in its own module.
        let declared = cx.links.homes.get(qualified).cloned();
        let hidden = |from: &crate::package::Home| {
            declared
                .as_ref()
                .is_some_and(|d| !crate::package::visible(d.vis, &d.home, from))
        };
        {
            let refs: Vec<(String, Span)> = cx
                .links
                .unwritten
                .iter()
                .filter(|(n, _, from)| hidden(from) && out.items.iter().any(|i| i.kind.name() == n))
                .map(|(n, at, _)| (n.clone(), *at))
                .collect();
            for (n, at) in refs {
                cx.err(
                    "E287",
                    at,
                    &n,
                    yan_diag::message("E287", &[("n", &n), ("f", f), ("qualified", qualified)]),
                );
            }
        }
    }
    Ok(ok.then_some(out))
}

/// The function a `meta.info` of a module reads its items from (RFC 0105 D4): the written
/// declarations the call may name and, of those the module's applications added (`generated`),
/// the ones visible to it, sorted by name. It takes a `Type` so that it runs at stage 0 only.
fn lister(r: &crate::package::Reflected, generated: &[(j::Vis, j::Item)], yn: bool) -> R<j::Item> {
    let span = r.span;
    let mut decls = r.written.clone();
    let prefix = format!("{}.", r.module);
    // An added item has the visibility of the declaration it was added beside (RFC 0104 D4).
    let visible = |(vis, _): &&(j::Vis, j::Item)| crate::package::visible(*vis, &r.decl, &r.from);
    for (vis, it) in generated.iter().filter(visible) {
        let name = it.kind.name();
        let name = name.strip_prefix(&prefix).unwrap_or(name);
        let s = match &it.kind {
            j::ItemKind::Const { ty, .. } => const_subject(ty, span),
            _ if !tparams(it).is_empty() => {
                unsupported(yan_diag::message("E017.meta_info_module", &[]))
            }
            _ => subject(it, span).map(|s| s.expect("an added type has a subject")),
        };
        let s = s.map_err(|u| u.at(span))?;
        decls.push((name.to_owned(), decl_info(name, &r.module, s, *vis, span)));
    }
    decls.sort_by(|a, b| a.0.cmp(&b.0));
    let named = |n: &str| j::Type::Named {
        path: vec![n.to_owned()],
        args: Vec::new(),
    };
    let list = expr(
        j::ExprKind::List(decls.into_iter().map(|(_, e)| e).collect()),
        span,
    );
    Ok(j::Item {
        decorators: Vec::new(),
        vis: j::Vis::Private,
        kind: j::ItemKind::Func(j::FuncDef {
            unsafe_at: None,
            name: r.lister.clone(),
            name_span: span,
            tparams: Vec::new(),
            params: vec![j::Param::Value {
                conv: None,
                name: "_".into(),
                span,
                ty: named("Type"),
                default: None,
            }],
            ret: Some(j::RetType {
                ty: Some(j::Type::Named {
                    path: vec![if yn { "List" } else { "list" }.into()],
                    args: vec![j::TArg::Type(named("DeclInfo"))],
                }),
                fail: Vec::new(),
                from: Vec::new(),
            }),
            uses: None,
            body: Some(j::Body {
                doc: None,
                contracts: Vec::new(),
                stmts: vec![j::Stmt {
                    kind: j::StmtKind::Return(Some(list)),
                    span,
                }],
            }),
            infer_fail: false,
        }),
        span,
        name_span: span,
    })
}

/// Run every application of an attribute function in `m` (D4) and add what they return.
pub(crate) fn expand(m: &mut j::Module, cx: &mut Cx) -> R<()> {
    let mut fns: HashSet<String> = HashSet::new();
    let mut marked: HashSet<String> = HashSet::new();
    for it in m.items.iter().filter(|it| is_attribute(it)) {
        let j::ItemKind::Func(f) = &it.kind else {
            continue;
        };
        marked.insert(f.name.clone());
        if well_typed(f) {
            fns.insert(f.name.clone());
        } else {
            cx.err(
                "E288",
                it.name_span,
                &f.name,
                yan_diag::message("E288", &[("name", &f.name)]),
            );
        }
    }
    if fns.is_empty() {
        // An application of a function that is E288 has nothing to run.
        for it in &mut m.items {
            strip(it, &marked);
        }
        for r in &cx.links.reflected {
            m.items.push(lister(r, &[], cx.yn)?);
        }
        return Ok(());
    }
    let this = cx.links.this.clone().unwrap_or_else(|| {
        std::path::Path::new(cx.file)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("main")
            .to_owned()
    });
    let mut added: Vec<(String, j::Vis, Added)> = Vec::new();
    let mut pending: Vec<(usize, usize)> = Vec::new();
    for (at, it) in m.items.iter().enumerate() {
        for (k, d) in it.decorators.iter().enumerate() {
            if matches!(d.path.as_slice(), [f] if fns.contains(f)) {
                pending.push((at, k));
            }
        }
    }
    // A module some `meta.info` reflects is listed once every application in it ran (RFC 0105
    // D4), so an application that reaches such a call waits for those of the reflected module.
    let reflected = cx.links.reflected.clone();
    let mut listed: HashSet<&str> = HashSet::new();
    let mut moved: std::collections::HashMap<&str, Vec<(j::Vis, j::Item)>> = Default::default();
    let unit = !cx.links.unit.is_empty();
    loop {
        let mut progress = false;
        for r in &reflected {
            let applies = |&(at, _): &(usize, usize)| {
                written(&m.items[at], unit).0.unwrap_or(&this) == r.module
            };
            if listed.contains(r.lister.as_str()) || pending.iter().any(applies) {
                continue;
            }
            // What the module's applications added becomes items now, for every lister of it.
            let generated = moved.entry(r.module.as_str()).or_insert_with(|| {
                let mut generated = Vec::new();
                for (module, vis, a) in &mut added {
                    if *module == r.module {
                        generated.extend(a.items.drain(..).map(|it| (*vis, it)));
                    }
                }
                m.items.extend(generated.iter().map(|(_, it)| it.clone()));
                generated
            });
            m.items.push(lister(r, generated, cx.yn)?);
            listed.insert(&r.lister);
            progress = true;
        }
        let mut waiting = Vec::new();
        for (at, k) in std::mem::take(&mut pending) {
            let it = &m.items[at];
            let d = &it.decorators[k];
            let [f] = d.path.as_slice() else { continue };
            let span = decorators::decorator_span(it, k);
            let (module, name) = written(it, unit);
            let (module, name) = (module.unwrap_or(&this).to_owned(), name.to_owned());
            let Some(subject) = subject(it, span).map_err(|u| u.at(span))? else {
                cx.err("E289", span, &name, yan_diag::message("E289", &[("f", f)]));
                continue;
            };
            let info = decl_info(&name, &module, subject, it.vis, span);
            let mut args = vec![j::Arg {
                name: None,
                span,
                kind: j::ArgKind::Expr(info),
            }];
            args.extend(d.args.iter().flatten().cloned());
            let call = construct(expr(j::ExprKind::Name(f.clone()), span), args, span);
            // The function's own spelling of `list[Decl]`.
            let ret = m
                .items
                .iter()
                .find_map(|i| match &i.kind {
                    j::ItemKind::Func(g) if g.name == *f => g.ret.as_ref()?.ty.clone(),
                    _ => None,
                })
                .expect("an attribute function has a return type");
            // A function's body is not what its attribute reads, and may use capabilities.
            let is_fn = matches!(it.kind, j::ItemKind::Func(_));
            let seed = if is_fn {
                format!("{call:?}")
            } else {
                format!("{it:?}")
            };
            let mut items = reify::reachable(m, &[seed], |i| is_fn && i == at);
            let reached = format!("{call:?}{items:?}");
            let unlisted = |r: &&crate::package::Reflected| {
                !listed.contains(r.lister.as_str()) && reached.contains(&r.lister)
            };
            if let Some(r) = reflected.iter().find(unlisted) {
                waiting.push((at, k, r.module.clone()));
                continue;
            }
            progress = true;
            for i in &mut items {
                strip(i, &fns);
            }
            let run = reify::Run {
                it,
                at: span,
                call,
                ret,
                items,
                callee: yan_diag::message("attrfn.attribute_function_2", &[("f", &f.to_string())]),
                call_errors: true,
                tparams: tparams(it).to_vec(),
            };
            let decls = match reify::eval(m, run, cx)? {
                Some((Stage0::Decls(ds), _)) => ds,
                // An empty list holds no `Decl` to tell it from other lists.
                Some((Stage0::Value(y::ConstVal::List(xs)), _)) if xs.is_empty() => Vec::new(),
                Some(_) => {
                    return unsupported(yan_diag::message("E017.attribute_function_result", &[]))
                        .map_err(|u| u.at(span));
                }
                None => continue,
            };
            if let Some(a) = check(m, it, f, span, decls, &fns, cx).map_err(|u| u.at(span))? {
                // A second impl of one trait for one type, whichever application or `@derive`
                // gave the first.
                for (ty, tr) in &a.derives {
                    let written = m
                        .items
                        .iter()
                        .any(|i| i.kind.name() == ty && derives(i, tr));
                    let again = added
                        .iter()
                        .any(|(_, _, b)| b.derives.contains(&(ty.clone(), tr.clone())));
                    if written || again {
                        cx.err(
                            "E220",
                            span,
                            tr,
                            yan_diag::message("E220", &[("ty", ty), ("tr", tr)]),
                        );
                    }
                }
                // A copied declaration is private here; the linker kept what it was declared.
                let vis = cx.links.homes.get(it.kind.name()).map_or(it.vis, |d| d.vis);
                added.push((module, vis, a));
            }
        }
        if waiting.is_empty() {
            if listed.len() == reflected.len() {
                break;
            }
            // The last applications ran; what is left is to list their modules.
            continue;
        }
        if !progress {
            for (at, k, reflects) in waiting {
                let it = &m.items[at];
                let f = it.decorators[k].path.join(".");
                cx.err(
                    "E294",
                    decorators::decorator_span(it, k),
                    it.kind.name(),
                    yan_diag::message("E294", &[("f", &f), ("reflects", &reflects)]),
                );
            }
            // The modules are listed without what these would have added.
            continue;
        }
        pending = waiting.into_iter().map(|(at, k, _)| (at, k)).collect();
    }
    for it in &mut m.items {
        strip(it, &marked);
    }
    for (_, _, a) in added {
        m.items.extend(a.items);
        for (ty, tr) in a.derives {
            let Some(it) = m.items.iter_mut().find(|i| i.kind.name() == ty) else {
                continue;
            };
            if derives(it, &tr) {
                continue;
            }
            let span = a.at;
            it.decorators.push(j::Decorator {
                span: Default::default(),
                path: vec!["derive".into()],
                args: Some(vec![j::Arg {
                    name: None,
                    span,
                    kind: j::ArgKind::Expr(expr(j::ExprKind::Name(tr), span)),
                }]),
            });
        }
    }
    Ok(())
}
