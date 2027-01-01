//! User type functions (10.4, RFC 0051 D3, D5): `type X = f(args)` where `f` is a function in
//! this module returning `Type`. The application runs on the stage-0 interpreter against the
//! module's own items, and the type it reifies is declared like a written one.

use std::collections::{HashMap, HashSet};

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;
use yan_interp::Stage0;

use crate::{Cx, R, stage0, unsupported};

/// The function an alias applies, when it is a function of the module returning `Type`.
pub(crate) fn type_fn<'a>(m: &'a j::Module, path: &[String]) -> Option<&'a j::Item> {
    let [name] = path else { return None };
    m.items.iter().find(|it| {
        matches!(&it.kind, j::ItemKind::Func(f) if &f.name == name
            && matches!(f.ret.as_ref().and_then(|r| r.ty.as_ref()),
                Some(j::Type::Named { path, args }) if *path == ["Type"] && args.is_empty()))
    })
}

/// The alias `type X = f(args)` at `it`, if `f` is a type function of `m`.
fn application<'a>(
    m: &j::Module,
    it: &'a j::Item,
) -> Option<(&'a str, &'a [String], &'a [j::Arg])> {
    let j::ItemKind::Type(j::TypeDef {
        name,
        rhs: j::TypeRhs::Alias(ts),
        ..
    }) = &it.kind
    else {
        return None;
    };
    let [j::Type::Call { path, args }] = ts.as_slice() else {
        return None;
    };
    type_fn(m, path)?;
    Some((name, path, args))
}

/// An argument as the memo key spells it: a literal, or a type name.
fn spell(e: &j::Expr) -> Option<String> {
    Some(match &e.kind {
        j::ExprKind::Name(n) => n.clone(),
        j::ExprKind::Index(b, k) => format!("{}[{}]", spell(b)?, spell(k)?),
        j::ExprKind::Tuple(xs) => xs.iter().map(spell).collect::<Option<Vec<_>>>()?.join(", "),
        _ => match crate::const_val(e) {
            Ok(v) => format!("{v:?}"),
            // A stage-0 constant or call: its spelling keys the run, and equal results unify
            // by the name the function gives the type.
            Err(_) => format!("{:?}", e.kind),
        },
    })
}

fn key(path: &[String], args: &[j::Arg]) -> R<String> {
    let mut parts = Vec::new();
    for a in args {
        match (&a.name, &a.kind) {
            (None, j::ArgKind::Expr(e)) => parts.push(spell(e).ok_or(()).or_else(|()| {
                unsupported(yan_diag::message("E017.type_function_argument_2", &[]))
            })?),
            _ => return unsupported(yan_diag::message("E017.named_type_function", &[])),
        }
    }
    Ok(format!("{}({})", path.join("."), parts.join(",")))
}

/// The names in `s`: each word, and each dotted run of words, which is how an item copied from
/// another module is named.
fn words(s: &str) -> impl Iterator<Item = &str> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    s.split(move |c: char| !(word(c) || c == '.'))
        .flat_map(move |run| std::iter::once(run).chain(run.split('.')))
        .filter(|w| !w.is_empty())
}

/// The debug text `s` of an item without the text of its string literals, which names no item: the
/// `DeclInfo` of a module `main` holds the word `main` (#4817).
fn code(mut s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    while let Some(at) = ["value: \"", "Lit(\""]
        .iter()
        .filter_map(|p| s.find(p).map(|i| i + p.len()))
        .min()
    {
        out.push_str(&s[..at]);
        s = &s[at..];
        let mut escaped = false;
        let end = s.find(|c| {
            let ends = c == '"' && !escaped;
            escaped = c == '\\' && !escaped;
            ends
        });
        s = &s[end.expect("a debug string ends")..];
    }
    out + s
}

/// The items of `m` that the texts `seeds` reach by name, leaving out those `skip` names and
/// the aliases still waiting to be applied: what a stage-0 run needs.
pub(crate) fn reachable(
    m: &j::Module,
    seeds: &[String],
    skip: impl Fn(usize) -> bool,
) -> Vec<j::Item> {
    let by_name: HashMap<&str, Vec<usize>> = {
        let mut h: HashMap<&str, Vec<usize>> = HashMap::new();
        for (i, it) in m.items.iter().enumerate() {
            if !skip(i) && !is_pending(it) {
                h.entry(it.kind.name()).or_default().push(i);
            }
        }
        h
    };
    let mut seen: HashSet<usize> = HashSet::new();
    let mut todo = seeds.to_vec();
    loop {
        while let Some(text) = todo.pop() {
            for w in words(&code(&text)) {
                for &i in by_name.get(w).into_iter().flatten() {
                    if seen.insert(i) {
                        todo.push(format!("{:?}", m.items[i]));
                    }
                }
            }
        }
        // An impl has no name to reach it by, and a method call names neither it nor its trait:
        // a run sees every impl for a type it reaches, and for a type that is no item of `m`.
        for (i, it) in m.items.iter().enumerate() {
            let j::ItemKind::Impl(im) = &it.kind else {
                continue;
            };
            let for_reached = match &im.for_ty {
                j::Type::Named { path, .. } => path.last().is_none_or(|n| {
                    by_name
                        .get(n.as_str())
                        .is_none_or(|ix| ix.iter().any(|i| seen.contains(i)))
                }),
                _ => true,
            };
            if for_reached && !skip(i) && seen.insert(i) {
                todo.push(format!("{it:?}"));
            }
        }
        if todo.is_empty() {
            break;
        }
    }
    let mut ix: Vec<usize> = seen.into_iter().collect();
    ix.sort_unstable();
    ix.into_iter().map(|i| m.items[i].clone()).collect()
}

fn is_pending(it: &j::Item) -> bool {
    matches!(&it.kind, j::ItemKind::Type(j::TypeDef { rhs: j::TypeRhs::Alias(ts), .. })
        if matches!(ts.as_slice(), [j::Type::Call { .. }]))
}

pub(crate) fn core_type(t: &y::Type) -> R<j::Type> {
    let arg = |a: &y::TArg| {
        Ok(match a {
            y::TArg::Type(t) => j::TArg::Type(core_type(t)?),
            y::TArg::Nat(n) => j::TArg::Int(n.clone()),
        })
    };
    match t {
        y::Type::Named(n) => Ok(j::Type::Named {
            path: n.path.clone(),
            args: n.args.iter().map(arg).collect::<R<_>>()?,
        }),
        y::Type::Tuple(xs) => Ok(j::Type::Named {
            path: vec!["tuple".into()],
            args: xs
                .iter()
                .map(|x| Ok(j::TArg::Type(core_type(x)?)))
                .collect::<R<_>>()?,
        }),
        _ => unsupported(yan_diag::message("E017.reified_field_type", &[])),
    }
}

fn hir_fields(fs: &[y::Field], at: Span) -> R<Vec<j::Field>> {
    fs.iter()
        .map(|f| {
            Ok(j::Field {
                decorators: f
                    .attrs
                    .iter()
                    .map(|a| j::Decorator {
                        path: vec![a.name.clone()],
                        args: None,
                        span: Default::default(),
                    })
                    .collect(),
                vis: f.vis,
                name: f.name.clone(),
                ty: core_type(&f.ty)?,
                ty_span: at,
                default: None,
            })
        })
        .collect()
}

/// The parameters of a reified generic declaration (RFC 0107 D4).
fn hir_tparams(ps: &[y::TParam]) -> R<Vec<j::TParam>> {
    ps.iter()
        .map(|p| match p.kind {
            y::Kind::Type => Ok(j::TParam::Type {
                name: p.name.clone(),
                bounds: p
                    .bounds
                    .iter()
                    .map(|b| {
                        Ok(j::Bound::Path {
                            path: b.path.clone(),
                            args: b
                                .args
                                .iter()
                                .map(|a| match a {
                                    y::TArg::Type(t) => core_type(t),
                                    y::TArg::Nat(_) => unsupported(yan_diag::message(
                                        "E017.value_type_arguments",
                                        &[],
                                    )),
                                })
                                .collect::<R<_>>()?,
                        })
                    })
                    .collect::<R<_>>()?,
            }),
            y::Kind::Nat => Ok(j::TParam::Value {
                name: p.name.clone(),
                ty: j::Type::Named {
                    path: vec!["Nat".into()],
                    args: Vec::new(),
                },
            }),
            y::Kind::Dim => unsupported(yan_diag::message("E017.reified_type_dim", &[])),
        })
        .collect()
}

/// A reified declaration as the item a written one would be.
pub(crate) fn hir_item(d: &y::Item, from: &j::Item) -> R<j::Item> {
    let at = from.span;
    let kind = match &d.kind {
        y::ItemKind::Record(r) => j::ItemKind::Record(j::Record {
            name: r.path.join("."),
            tparams: hir_tparams(&r.tparams)?,
            doc: None,
            fields: hir_fields(&r.fields, at)?,
            positional: 0,
        }),
        y::ItemKind::Sum(s) => {
            let variants = s
                .variants
                .iter()
                .map(|v| {
                    Ok(j::Variant {
                        decorators: Vec::new(),
                        name: v.name.clone(),
                        name_span: at,
                        fields: hir_fields(v.fields.as_deref().unwrap_or(&[]), at)?,
                    })
                })
                .collect::<R<_>>()?;
            j::ItemKind::Type(j::TypeDef {
                name: s.path.join("."),
                tparams: hir_tparams(&s.tparams)?,
                rhs: j::TypeRhs::Sum(variants),
                where_: None,
            })
        }
        // Desugar has run: a newtype is a record with the one field `value`.
        y::ItemKind::Newtype(n) => j::ItemKind::Record(j::Record {
            name: n.path.join("."),
            tparams: Vec::new(),
            doc: None,
            fields: vec![j::Field {
                decorators: Vec::new(),
                vis: n.vis,
                name: "value".into(),
                ty: core_type(&n.ty)?,
                ty_span: at,
                default: None,
            }],
            positional: 0,
        }),
        _ => return unsupported(yan_diag::message("E017.reified_declaration_kind", &[])),
    };
    let mut decorators: Vec<j::Decorator> = d
        .attrs
        .iter()
        .map(|a| j::Decorator {
            path: vec![a.name.clone()],
            args: None,
            span: Default::default(),
        })
        .collect();
    if matches!(d.kind, y::ItemKind::Newtype(_)) {
        decorators.push(crate::desugar::newtype_mark(None));
    }
    Ok(j::Item {
        decorators,
        vis: from.vis,
        kind,
        span: at,
        name_span: from.name_span,
    })
}

pub(crate) fn names(it: &j::Item) -> Vec<String> {
    let mut ns = vec![it.kind.name().to_owned()];
    if let j::ItemKind::Type(j::TypeDef {
        rhs: j::TypeRhs::Sum(vs),
        ..
    }) = &it.kind
    {
        ns.extend(vs.iter().map(|v| v.name.clone()));
    }
    ns
}

/// A stage-0 run of one call for the item `it`: the call, the type it gives, the items it may
/// name, and how diagnostics name the callee.
pub(crate) struct Run<'a> {
    pub it: &'a j::Item,
    pub at: Span,
    pub call: j::Expr,
    pub ret: j::Type,
    pub items: Vec<j::Item>,
    pub callee: String,
    /// Report the call's own errors at `at`; a type application's are its function's.
    pub call_errors: bool,
    /// The type parameters the call is written over: those of a generic declaration an
    /// attribute function is applied to.
    pub tparams: Vec<j::TParam>,
}

/// Run `r.call` on the stage-0 interpreter against `r.items`, or give none after reporting why
/// there is no result.
pub(crate) fn eval(
    m: &j::Module,
    r: Run,
    cx: &mut Cx,
) -> R<Option<(Stage0, crate::package::Homes)>> {
    let Run {
        it,
        at,
        call,
        ret,
        mut items,
        callee,
        call_errors,
        tparams,
    } = r;
    // The run makes a derived impl itself, from the `@derive` its type carries. A written impl
    // of the same trait for that type is E220 where it is written, and is no part of the run.
    let derives: HashSet<(String, String)> = items
        .iter()
        .flat_map(|i| {
            let derives = i.decorators.iter().filter(|d| d.path == ["derive"]);
            derives
                .flat_map(|d| d.args.iter().flatten())
                .filter_map(|a| match &a.kind {
                    j::ArgKind::Expr(j::Expr {
                        kind: j::ExprKind::Name(tr),
                        ..
                    }) => Some((tr.clone(), i.kind.name().to_owned())),
                    _ => None,
                })
        })
        .collect();
    items.retain(|i| {
        let j::ItemKind::Impl(im) = &i.kind else {
            return true;
        };
        let j::Type::Named { path, .. } = &im.for_ty else {
            return true;
        };
        crate::derived::site(i, cx).is_none()
            && !derives.contains(&(im.trait_.join("."), path.join(".")))
    });
    let name = it.kind.name().to_owned();
    if cx.untrusted {
        cx.err("E261", at, &name, yan_diag::message("E261", &[]));
        return Ok(None);
    }
    let fname = "__stage0_application".to_owned();
    let driver = j::FuncDef {
        unsafe_at: None,
        name: fname.clone(),
        name_span: at,
        tparams: tparams
            .iter()
            .map(|p| match p {
                j::TParam::Value { name, .. } => j::TParam::Type {
                    name: name.clone(),
                    bounds: Vec::new(),
                },
                p => p.clone(),
            })
            .collect(),
        params: Vec::new(),
        ret: Some(j::RetType {
            ty: Some(ret),
            fail: Vec::new(),
            from: Vec::new(),
        }),
        uses: None,
        body: Some(j::Body {
            doc: None,
            contracts: Vec::new(),
            stmts: vec![j::Stmt {
                kind: j::StmtKind::Return(Some(call)),
                span: at,
            }],
        }),
        infer_fail: false,
    };
    let mut pre = j::Module {
        header: Vec::new(),
        attrs: m.attrs.clone(),
        doc: None,
        items,
        reexports: Vec::new(),
    };
    let active = crate::derived::active(cx);
    crate::derived::strip(&mut pre.items, &active);
    let mut stubs = crate::s0impls::rejected(&mut pre.items, &callee);
    let inside = crate::s0impls::inside(&mut pre.items, it, &callee, &mut stubs);
    if let Some(what) = crate::s0caps::violation(&pre.items) {
        cx.err(
            "E268",
            at,
            &name,
            yan_diag::message("E268", &[("what", &what), ("callee", &callee)]),
        );
        return Ok(None);
    }
    pre.items.push(j::Item {
        decorators: Vec::new(),
        vis: j::Vis::Private,
        kind: j::ItemKind::Func(driver),
        span: at,
        name_span: at,
    });
    let opts = crate::Options {
        strict: cx.strict,
        release: cx.release,
        prove: false,
        yn: cx.yn,
        ffi: cx.ffi,
        untrusted: cx.untrusted,
        tools: false,
        library: cx.library,
    };
    let within = |f: &mut dyn FnMut() -> R<(y::Module, Vec<yan_diag::Diagnostic>)>| {
        crate::s0impls::within(inside.clone(), || crate::derived::within(active.clone(), f))
    };
    // In a unit the run's items are at the unit's lines, each in its own module (RFC 0187 D3).
    let mut links = crate::package::Linked {
        homes: cx.links.homes.clone(),
        options: cx.links.options.clone(),
        unit: cx.links.unit.clone(),
        cap_libraries: cx.links.cap_libraries.clone(),
        ..Default::default()
    };
    let owner = match &it.kind {
        j::ItemKind::Impl(i) => cx
            .site
            .as_ref()
            .and_then(|(_, ty)| links.homes.get(ty))
            .or_else(|| links.homes.get(&crate::package::impl_key(i))),
        _ => links.homes.get(&name),
    };
    if let Some(owner) = owner.cloned() {
        links.homes.insert(fname.clone(), owner);
    }
    let mut elaborate = |pre: &j::Module| {
        within(&mut || {
            let (core, _, diags) =
                crate::elaborate_linked(cx.file, cx.src, pre.clone(), opts, None, &mut links)?;
            let errors: Vec<_> = diags
                .into_iter()
                .filter(|d| d.severity == yan_diag::Severity::Error)
                .collect();
            Ok((core, errors))
        })
    };
    let (mut core, mut errors) = elaborate(&pre)?;
    let unchecked = crate::s0impls::unchecked(&mut pre.items, &errors);
    if !unchecked.is_empty() {
        stubs.extend(unchecked);
        (core, errors) = elaborate(&pre)?;
    }
    // The driver is written over a value parameter as over a type one, and reads as `Nat` in Core.
    for item in &mut core.items {
        if let y::ItemKind::Fn(f) = &mut item.kind
            && f.path == [fname.clone()]
        {
            for p in &mut f.tparams {
                if tparams
                    .iter()
                    .any(|t| matches!(t, j::TParam::Value { name, .. } if *name == p.name))
                {
                    (p.comptime, p.kind) = (true, y::Kind::Nat);
                }
            }
        }
    }
    if !errors.is_empty() {
        crate::derived::relay_cycles(&errors, cx);
        // The callee's own errors are reported where it is defined.
        if call_errors {
            for d in errors.into_iter().filter(|d| d.item == fname) {
                cx.err(&d.code, at, &name, d.message);
            }
        }
        return Ok(None);
    }
    // An impl for an instance of a generic type dispatches on type arguments, and a generic
    // sum needs its type argument (#2925, #2939), so stage 0 runs them monomorphized, as every
    // backend does.
    let written = core.clone();
    if yan_opt::has_instance_impls(&core) || yan_opt::has_typed_generic_sums(&core) {
        core = match crate::s0mono::monomorphize(cx.file, &core, &fname, &mut links.homes) {
            Ok(m) => m,
            Err(yan_opt::Error::Diag(d)) => {
                cx.err(&d.code, at, &name, d.message);
                return Ok(None);
            }
            Err(yan_opt::Error::Unsupported(what)) => {
                return unsupported(yan_diag::message("E017.stage", &[("what", &what)]));
            }
        };
    }
    // The reduced module holds the package's items and, by other names, the std ones.
    let own: HashSet<&str> = pre.items.iter().map(|i| i.kind.name()).collect();
    let std = |n: &str| !own.contains(n);
    let ran = {
        let access = crate::package::reflects(&links.homes, &std, &std);
        let limits = stage0::limits(it)?;
        crate::s0impls::within(inside.clone(), || {
            crate::derived::within(active.clone(), || {
                let (r, steps) = yan_interp::stage0(&core, &written, &fname, limits, &access);
                crate::stage0_profile::add(cx.file, at, &callee, steps);
                r
            })
        })
    };
    let (code, msg) = match ran {
        Ok(v) => return Ok(Some((v, links.homes))),
        Err(yan_interp::Stop::Panic(p)) if reported(&p.kind).is_some() => {
            let code = reported(&p.kind).expect("matched");
            cx.err(code, at, &name, p.message.clone());
            let notes = cx.diags.last_mut().map(|d| &mut d.notes).expect("pushed");
            notes.push(yan_diag::message(
                "E292.note_raised",
                &[("callee", &callee.to_string())],
            ));
            notes.extend(p.trace.iter().filter(|f| f.item != fname).map(|f| {
                yan_diag::message(
                    "reify.stage_backtrace",
                    &[
                        ("item", &f.item.to_string()),
                        ("line", &f.at.line.to_string()),
                        ("col", &f.at.col.to_string()),
                    ],
                )
            }));
            return Ok(None);
        }
        Err(yan_interp::Stop::Panic(p)) if crate::derived::cycle(&p, &active).is_some() => {
            let (derive, ty) = crate::derived::cycle(&p, &active).expect("matched");
            crate::derived::report_cycle(*derive, ty, at, &callee, cx);
            return Ok(None);
        }
        Err(yan_interp::Stop::Panic(p)) if crate::s0impls::called(&p, &stubs).is_some() => {
            let s = crate::s0impls::called(&p, &stubs).expect("matched");
            cx.err(&s.code, at, &name, s.message.clone());
            cx.label(s.at, &yan_diag::message("reify.label_stage_method", &[]));
            return Ok(None);
        }
        Err(yan_interp::Stop::Panic(p)) if p.kind == yan_interp::STAGE0_EXTERN => {
            ("E268", stage0::extern_diagnostic(&p.message, &callee))
        }
        Err(yan_interp::Stop::Panic(p)) => (
            "E260",
            yan_diag::message(
                "reify.stage_evaluation_panicked",
                &[
                    ("kind", &p.kind.to_string()),
                    ("message", &p.message.to_string()),
                ],
            ),
        ),
        Err(yan_interp::Stop::Limit(what)) => (
            "E261",
            yan_diag::message("reify.stage_evaluation_exceeded", &[("what", what)]),
        ),
        Err(yan_interp::Stop::Unsupported(what)) => {
            return unsupported(yan_diag::message(
                "E017.stage",
                &[("what", &what.to_string())],
            ));
        }
    };
    cx.err(code, at, &name, msg);
    Ok(None)
}

/// The code a stage-0 panic of this kind is reported as at the application, with the stage
/// backtrace: `compile_error` (E270), and a reifier call that breaks the parameter rule (E292,
/// RFC 0107 D4) or declares a name 13.1 does not allow (E112, E110, RFC 0176 D4).
fn reported(kind: &str) -> Option<&'static str> {
    match kind {
        "compile_error" => Some("E270"),
        k if k == yan_interp::REIFY_PARAMS => Some("E292"),
        k if k == yan_interp::REIFY_TYPE_NAME => Some("E112"),
        k if k == yan_interp::REIFY_FIELD_NAME => Some("E110"),
        _ => None,
    }
}

/// Run `path(args)` at stage 0 and give the type it reifies, or none after reporting why there
/// is none.
fn run(
    m: &j::Module,
    at: usize,
    path: &[String],
    args: &[j::Arg],
    cx: &mut Cx,
) -> R<Option<(yan_interp::Reified, crate::package::Homes)>> {
    let it = &m.items[at];
    let call = j::Expr {
        kind: j::ExprKind::Call(
            Box::new(j::Expr {
                kind: j::ExprKind::Name(path[0].clone()),
                span: it.span,
                paren: false,
            }),
            args.to_vec(),
        ),
        span: it.span,
        paren: false,
    };
    let r = Run {
        it,
        at: it.span,
        call,
        ret: j::Type::Named {
            path: vec!["Type".into()],
            args: Vec::new(),
        },
        items: reachable(m, &[format!("{it:?}")], |i| {
            i == at || application(m, &m.items[i]).is_some()
        }),
        callee: format!("type function `{}`", path.join(".")),
        call_errors: false,
        tparams: Vec::new(),
    };
    match eval(m, r, cx)? {
        Some((Stage0::Type(r), homes)) => Ok(Some((r, homes))),
        Some(_) => {
            let name = it.kind.name().to_owned();
            let msg = yan_diag::message(
                "reify.did_give_type",
                &[("path", &path.join(".").to_string())],
            );
            cx.err("E262", it.span, &name, msg);
            Ok(None)
        }
        None => Ok(None),
    }
}

/// Apply each `type X = f(args)` of `m` whose `f` is one of its type functions, in source
/// order: the reified declarations join the module, and `X` becomes an alias of the type
/// (E265 when a name is taken). A failed alias is dropped, so its uses are E200. Returns the failed aliases.
pub(crate) fn expand(m: &mut j::Module, cx: &mut Cx) -> R<Vec<String>> {
    let mut broken = order(m, cx);
    let mut memo: HashMap<String, String> = HashMap::new();
    let mut at = 0;
    while at < m.items.len() {
        let Some((alias, path, args)) = application(m, &m.items[at]) else {
            at += 1;
            continue;
        };
        let (alias, path, args) = (alias.to_owned(), path.to_vec(), args.to_vec());
        let span = m.items[at].span;
        let k = key(&path, &args).map_err(|u| u.at(span))?;
        let target = match memo.get(&k) {
            Some(t) => t.clone(),
            None => {
                let Some((r, homes)) = run(m, at, &path, &args, cx)? else {
                    broken.push(alias);
                    m.items.remove(at);
                    continue;
                };
                let y::Type::Named(top) = &r.ty else {
                    return unsupported(yan_diag::message("E017.reified_type_nominal", &[]))
                        .map_err(|u| u.at(span));
                };
                let from = m.items[at].clone();
                let mut generated = Vec::new();
                for d in &r.decls {
                    generated.push(hir_item(d, &from).map_err(|u| u.at(span))?);
                }
                let taken: HashSet<String> = m
                    .items
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != at)
                    .flat_map(|(_, it)| names(it))
                    .collect();
                let clash = generated
                    .iter()
                    .flat_map(names)
                    .find(|n| taken.contains(n) && !generated.iter().any(|g| m.items.contains(g)));
                if let Some(n) = clash {
                    cx.err(
                        "E265",
                        span,
                        &alias,
                        yan_diag::message(
                            "E265.reifies_name_already",
                            &[("path", &path.join(".").to_string()), ("n", &n)],
                        ),
                    );
                    broken.push(alias);
                    m.items.remove(at);
                    continue;
                }
                // A reified type is declared where its reifier call is written (RFC 0103 D3.4).
                let owners: Option<Vec<_>> = r
                    .written_in
                    .iter()
                    .map(|by| crate::package::declaring_home(&homes, by, true))
                    .collect();
                let Some(owners) = owners.filter(|os| os.len() == generated.len()) else {
                    cx.err(
                        "E017",
                        span,
                        &alias,
                        crate::unsupported_message(
                            "a reified declaration without a declaring module",
                        ),
                    );
                    broken.push(alias);
                    m.items.remove(at);
                    continue;
                };
                for (g, home) in generated.iter().zip(owners) {
                    let d = crate::package::Declared {
                        home,
                        vis: g.vis,
                        newtype: false,
                    };
                    cx.links.homes.insert(g.kind.name().to_owned(), d);
                }
                let new: Vec<j::Item> = generated
                    .into_iter()
                    .filter(|g| !m.items.contains(g))
                    .collect();
                m.items.extend(new);
                let t = top.path.join(".");
                memo.insert(k, t.clone());
                t
            }
        };
        if alias == target {
            m.items.remove(at);
        } else {
            m.items[at].kind = j::ItemKind::Type(j::TypeDef {
                name: alias,
                tparams: Vec::new(),
                rhs: j::TypeRhs::Alias(vec![j::Type::Named {
                    path: vec![target],
                    args: Vec::new(),
                }]),
                where_: None,
            });
            at += 1;
        }
    }
    Ok(broken)
}

/// Put the applications in dependency order (an argument that names another application's alias
/// needs it applied first), and drop the ones that depend on their own result with E261.
fn order(m: &mut j::Module, cx: &mut Cx) -> Vec<String> {
    let slots: Vec<usize> = (0..m.items.len())
        .filter(|&i| application(m, &m.items[i]).is_some())
        .collect();
    let names: Vec<String> = slots
        .iter()
        .map(|&i| m.items[i].kind.name().to_owned())
        .collect();
    let deps: Vec<Vec<usize>> = slots
        .iter()
        .map(|&i| {
            let (_, _, args) = application(m, &m.items[i]).expect("an application");
            let text = format!("{args:?}");
            let used: HashSet<&str> = words(&text).collect();
            (0..names.len())
                .filter(|&k| used.contains(names[k].as_str()))
                .collect()
        })
        .collect();
    let mut done: Vec<usize> = Vec::new();
    while done.len() < slots.len() {
        let next = (0..slots.len())
            .find(|k| !done.contains(k) && deps[*k].iter().all(|d| done.contains(d)));
        match next {
            Some(k) => done.push(k),
            None => break,
        }
    }
    let cyclic: Vec<usize> = (0..slots.len()).filter(|k| !done.contains(k)).collect();
    let items: Vec<j::Item> = slots.iter().map(|&i| m.items[i].clone()).collect();
    for (pos, &k) in done.iter().chain(&cyclic).enumerate() {
        m.items[slots[pos]] = items[k].clone();
    }
    let mut broken = Vec::new();
    for &k in &cyclic {
        cx.err(
            "E261",
            items[k].span,
            &names[k],
            yan_diag::message(
                "E261.depends_own_result",
                &[("index", &names[k].to_string())],
            ),
        );
        broken.push(names[k].clone());
    }
    for &i in slots[done.len()..].iter().rev() {
        m.items.remove(i);
    }
    broken
}

/// D5: a function returning `Type` is called only at stage 0, from another one or under `#`.
pub(crate) fn stage0_only(g: &crate::Globals, item: &str, callee: &str, at: Span, cx: &mut Cx) {
    let stage0 = item.starts_with("__stage0_") || g.stage0_fn(item);
    if !stage0 {
        cx.err(
            "E262",
            at,
            item,
            if g.fns[callee].ret == crate::Ty::Type {
                yan_diag::message("reify.returns_type_which", &[("callee", callee)])
            } else {
                yan_diag::message("reify.returns_decl_s", &[("callee", callee)])
            },
        );
    }
}

/// D6: Yan Agent applies type functions but does not define one (14, L5). A copy of the package
/// is judged by its own module's surface and named as there (RFC 0187 D2); std's are not the
/// package's.
pub(crate) fn surface(m: &j::Module, cx: &mut Cx) {
    let own = cx.module_options();
    for it in &m.items {
        if cx.links.item_options(it, own).yn || cx.links.is_std(it.kind.name()) {
            continue;
        }
        if let j::ItemKind::Func(f) = &it.kind
            && type_fn(m, std::slice::from_ref(&f.name)).is_some()
        {
            let name = crate::attrfn::written(it, !cx.links.unit.is_empty()).1;
            cx.err(
                "E283",
                it.name_span,
                &f.name,
                yan_diag::message("E283.returns_type_yan", &[("name", name)]),
            );
        }
    }
}
