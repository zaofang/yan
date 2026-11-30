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

/// D6: Yan Agent applies attribute functions but does not define one (14, L5).
pub(crate) fn surface(m: &j::Module, cx: &mut Cx) {
    if cx.yn {
        return;
    }
    let own = |it: &&j::Item| is_attribute(it) && it.span.line < PULLED;
    for it in m.items.iter().filter(own) {
        let name = it.kind.name();
        cx.err(
            "E283",
            it.name_span,
            name,
            format!("`{name}` is an attribute function; Yan Agent applies attribute functions but does not define them, so define it in Yan"),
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
                        return unsupported(
                            "an attribute function on a function with a parameter of this type",
                        );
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
        _ => unsupported("an attribute function on a function with a parameter of this type"),
    }
}

/// The type parameters a type declaration's `Subject` is written over.
fn tparams(it: &j::Item) -> &[j::TParam] {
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
            match p {
                j::TParam::Type { name, .. } => {
                    args.push(expr(j::ExprKind::Name(name.clone()), span));
                }
                j::TParam::Value { .. } => {
                    return unsupported(
                        "an attribute function on a declaration with a value parameter",
                    );
                }
            }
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
                return unsupported("an attribute function on a generic declaration");
            }
            let mut params = Vec::new();
            for p in &f.params {
                match p {
                    j::Param::Value { ty, .. } => params.push(type_expr(ty, span)?),
                    // `/` marks the parameters before it; it is not one.
                    j::Param::Slash => {}
                    j::Param::Pack { .. } => {
                        return unsupported("an attribute function on a function with a pack");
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
        C::Lit(L::Unit) | C::Call(..) => return unsupported("a `const_item` value of this form"),
    })
}

/// The module a copied declaration is from, and its name there; the linker names the copy
/// `module.name`.
fn written(it: &j::Item) -> (Option<&str>, &str) {
    let name = it.kind.name();
    match name.rsplit_once('.') {
        Some((module, n)) if it.span.line >= PULLED => (Some(module), n),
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
    let (module, target) = written(from);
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
            format!("attribute function `{f}` {why}"),
        );
    };
    for d in decls {
        match d {
            DeclOut::Forged => e266(cx, "returned a `Decl` that `std.meta` did not build".into()),
            DeclOut::Type(r) => {
                for d in &r.decls {
                    if let Some(a) = d
                        .attrs
                        .iter()
                        .find(|a| BUILTIN.contains(&a.name.as_str()) || fns.contains(&a.name))
                    {
                        let what = if fns.contains(&a.name) {
                            "an attribute function"
                        } else {
                            "a built-in attribute"
                        };
                        e266(cx, format!("returned a type carrying `@{}`, {what}", a.name));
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
                    format!("`const_item` `{name}`: {what} cannot cross into run time; only data is materialized"),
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
                    e266(cx, "returned a `derived_impl` of a type that is not nominal".into());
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
            format!(
                "returned an item named `{target}`, which would replace the declaration it is on"
            ),
        );
    }
    for (ty, tr) in &out.derives {
        if !(made.contains(ty) || is_type && ty == qualified) {
            e266(
                cx,
                format!(
                    "returned an impl of `{tr}` for `{ty}`, which is neither `{target}` nor a type this call made"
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
                format!("attribute function `{f}` adds `{n}`, a name already taken; rename it"),
            );
        }
    }
    let ok = cx.diags.len() == before;
    if let Some(module) = module {
        qualify(&mut out, module);
        // D4: what an application adds has its declaration's visibility.
        let hidden = cx
            .links
            .homes
            .get(qualified)
            .is_some_and(|d| !crate::package::visible(d.vis, &d.home, &Default::default()));
        if hidden {
            let refs: Vec<(String, Span)> = cx
                .links
                .unwritten
                .iter()
                .filter(|(n, _)| out.items.iter().any(|i| i.kind.name() == n))
                .cloned()
                .collect();
            for (n, at) in refs {
                cx.err(
                    "E287",
                    at,
                    &n,
                    format!("`{n}` is added by `@{f}` on `{qualified}`, which this module cannot name; an added item has the visibility of its declaration"),
                );
            }
        }
    }
    Ok(ok.then_some(out))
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
                format!(
                    "`{}` is marked `@attribute` but is not `Fn(DeclInfo, ...) -> list[Decl]`",
                    f.name
                ),
            );
        }
    }
    if fns.is_empty() {
        // An application of a function that is E288 has nothing to run.
        for it in &mut m.items {
            strip(it, &marked);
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
    let mut added: Vec<Added> = Vec::new();
    for at in 0..m.items.len() {
        let it = &m.items[at];
        for (k, d) in it.decorators.iter().enumerate() {
            let [f] = d.path.as_slice() else { continue };
            if !fns.contains(f) {
                continue;
            }
            let span = decorators::decorator_span(it, k);
            let (module, name) = written(it);
            let (module, name) = (module.unwrap_or(&this).to_owned(), name.to_owned());
            let Some(subject) = subject(it, span).map_err(|u| u.at(span))? else {
                cx.err(
                    "E289",
                    span,
                    &name,
                    format!("attribute function `{f}` is applied to a declaration that is not a record, sum, newtype, trait or function"),
                );
                continue;
            };
            let info = construct(
                expr(j::ExprKind::Name("DeclInfo".into()), span),
                vec![
                    field("name", text(&name, span)),
                    field("module", text(&module, span)),
                    field("subject", subject),
                    field("vis", vis_expr(it.vis, span)),
                ],
                span,
            );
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
            for i in &mut items {
                strip(i, &fns);
            }
            let run = reify::Run {
                it,
                at: span,
                call,
                ret,
                items,
                callee: format!("attribute function `{f}`"),
                call_errors: true,
                tparams: tparams(it).to_vec(),
            };
            let decls = match reify::eval(m, run, cx)? {
                Some(Stage0::Decls(ds)) => ds,
                // An empty list holds no `Decl` to tell it from other lists.
                Some(Stage0::Value(y::ConstVal::List(xs))) if xs.is_empty() => Vec::new(),
                Some(_) => {
                    return unsupported("an attribute function result that is not `Decl`s")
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
                        .any(|b| b.derives.contains(&(ty.clone(), tr.clone())));
                    if written || again {
                        cx.err(
                            "E220",
                            span,
                            tr,
                            format!("`{ty}` already implements `{tr}`"),
                        );
                    }
                }
                added.push(a);
            }
        }
    }
    for it in &mut m.items {
        strip(it, &marked);
    }
    for a in added {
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
