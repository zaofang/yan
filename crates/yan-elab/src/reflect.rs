//! Reflected field access (RFC 0103 D6): in `x.(f)`, `f` is a stage-0 `FieldInfo`, and only its
//! `name` is read. A `#for f in fields` whose body writes `x.(f)` has its sequence run on the
//! stage-0 interpreter here; lowering unrolls the loop over the names and rewrites each `x.(f)`
//! to the ordinary place `x.name` before anything is checked. In the loop body `f.name` is the
//! name as a `str` literal and `f.vis` the level as its `Vis` variant.

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;
use yan_interp::Stage0;

use crate::lower::{stmt_exprs, sub_blocks, walk};
use crate::reify::{Run, eval, reachable};
use crate::{Cx, R, derived};

/// What a reflecting `#for` knows of the field of one iteration.
#[derive(Clone, Debug)]
pub(crate) struct Field {
    pub name: String,
    /// The `Vis` variant, read only when the body names `f.vis`.
    pub vis: Option<String>,
    /// The field's type annotation, where a type that does not satisfy the body is reported.
    pub ty_span: Option<Span>,
}

/// Fills `cx.reflected` with the fields of every `#for` in `m` that reflects on its target.
pub(crate) fn expand(m: &j::Module, cx: &mut Cx) -> R<()> {
    for it in &m.items {
        let fns = match &it.kind {
            j::ItemKind::Func(f) => vec![f],
            j::ItemKind::Impl(i) => i.fns.iter().map(|(_, f)| f).collect(),
            _ => continue,
        };
        cx.site = derived::site(it, cx);
        let start = cx.diags.len();
        for f in fns {
            if let Some(body) = &f.body {
                loops(m, it, &body.stmts, cx)?;
            }
        }
        derived::resite(start, cx);
    }
    cx.site = None;
    Ok(())
}

fn loops(m: &j::Module, it: &j::Item, stmts: &[j::Stmt], cx: &mut Cx) -> R<()> {
    for s in stmts {
        if let j::StmtKind::StageFor { target, iter, body } = &s.kind
            && !matches!(iter.kind, j::ExprKind::List(_))
            && reflects_on(body, &|x| {
                matches!(&x.kind, j::ExprKind::Reflect(_, f) if f == target)
                    || read_of(x, target).is_some()
            })
        {
            let names = column(m, it, iter, "name", "Str", cx)?;
            let vis = if reflects_on(body, &|x| read_of(x, target) == Some("vis")) {
                column(m, it, iter, "vis", "Vis", cx)?
            } else {
                Vec::new()
            };
            let fields = names
                .into_iter()
                .enumerate()
                .map(|(i, name)| Field {
                    ty_span: ty_span(m, cx, &name),
                    name,
                    vis: vis.get(i).cloned(),
                })
                .collect();
            cx.reflected.insert((iter.span, cx.site.clone()), fields);
        } else if let j::StmtKind::StageFor { target, iter, body } = &s.kind
            && !matches!(iter.kind, j::ExprKind::List(_))
        {
            let used = reflects_on(
                body,
                &|x| matches!(&x.kind, j::ExprKind::Name(n) if n == target),
            );
            let seq = sequence(m, it, iter, used.then_some(target.as_str()), cx)?;
            cx.sequences.insert((iter.span, cx.site.clone()), seq);
        }
        for b in sub_blocks(s) {
            loops(m, it, b, cx)?;
        }
    }
    Ok(())
}

/// The type annotation of field `name` of the record a `derived` impl is for.
fn ty_span(m: &j::Module, cx: &Cx, name: &str) -> Option<Span> {
    let (_, ty) = cx.site.as_ref()?;
    m.items.iter().find_map(|it| match &it.kind {
        j::ItemKind::Record(r) if r.name == *ty => r
            .fields
            .iter()
            .find(|f| f.name == name)
            .map(|f| f.ty_span)
            .filter(|s| s.line > 0),
        _ => None,
    })
}

/// The `FieldInfo` field that `e` reads of `target`, when `e` is `target.field`.
pub(crate) fn read_of<'a>(e: &'a j::Expr, target: &str) -> Option<&'a str> {
    match &e.kind {
        j::ExprKind::Attr(x, field, _)
            if matches!(&x.kind, j::ExprKind::Name(n) if n == target)
                && matches!(field.as_str(), "name" | "vis" | "ty") =>
        {
            Some(field)
        }
        _ => None,
    }
}

fn reflects_on(stmts: &[j::Stmt], hit: &dyn Fn(&j::Expr) -> bool) -> bool {
    stmts.iter().any(|s| {
        let mut found = false;
        for e in stmt_exprs(s) {
            walk(e, &mut |x| found |= hit(x));
        }
        found || sub_blocks(s).into_iter().any(|b| reflects_on(b, hit))
    })
}

/// Field `field` (of type `ty`) of each `FieldInfo` of `iter`, read at stage 0: a `str` as its
/// text, a variant as its name. Empty after an error.
fn column(
    m: &j::Module,
    it: &j::Item,
    iter: &j::Expr,
    field: &str,
    ty: &str,
    cx: &mut Cx,
) -> R<Vec<String>> {
    const HELPER: &str = "__reflect_names";
    let at = iter.span;
    let ex = |kind| j::Expr {
        kind,
        span: at,
        paren: false,
    };
    let named = |n: &str, args: Vec<j::Type>| j::Type::Named {
        path: vec![n.to_owned()],
        args: args.into_iter().map(j::TArg::Type).collect(),
    };
    let name = |n: &str| Box::new(ex(j::ExprKind::Name(n.into())));
    let attr = |x, n: &str| Box::new(ex(j::ExprKind::Attr(x, n.into(), at)));
    let arg = |e| j::Arg {
        name: None,
        kind: j::ArgKind::Expr(e),
        span: at,
    };
    let strs = named("List", vec![named(ty, Vec::new())]);
    // A lambda runs at stage 0 only inside a function, so the read is one.
    let name_of = ex(j::ExprKind::Lambda(
        vec!["f".into()],
        attr(name("f"), field),
    ));
    let helper = j::FuncDef {
        unsafe_at: None,
        name: HELPER.into(),
        name_span: at,
        tparams: Vec::new(),
        params: vec![j::Param::Value {
            conv: None,
            name: "fs".into(),
            span: at,
            ty: named("List", vec![named("FieldInfo", Vec::new())]),
            default: None,
        }],
        ret: Some(j::RetType {
            ty: Some(strs.clone()),
            fail: Vec::new(),
            from: Vec::new(),
        }),
        uses: None,
        body: Some(j::Body {
            doc: None,
            contracts: Vec::new(),
            stmts: vec![j::Stmt {
                kind: j::StmtKind::Return(Some(ex(j::ExprKind::Call(
                    attr(name("fs"), "map"),
                    vec![arg(name_of)],
                )))),
                span: at,
            }],
        }),
        infer_fail: false,
    };
    let mut items = reachable(m, &[format!("{iter:?}")], |_| false);
    items.push(j::Item {
        decorators: Vec::new(),
        vis: j::Vis::Private,
        kind: j::ItemKind::Func(helper),
        span: at,
        name_span: at,
    });
    let run = Run {
        it,
        at,
        call: ex(j::ExprKind::Call(name(HELPER), vec![arg(iter.clone())])),
        ret: strs,
        items,
        callee: yan_diag::message("reflect.sequence", &[]),
        call_errors: true,
        tparams: impl_tparams(it),
    };
    let before = cx.diags.len();
    let ran = eval(m, run, cx)?;
    if let Some((Stage0::Value(y::ConstVal::List(xs)), _)) = ran {
        return Ok(xs
            .into_iter()
            .filter_map(|x| match x {
                y::ConstVal::Lit(y::Literal::Str(s)) => Some(s),
                y::ConstVal::Path { path, .. } => path.last().cloned(),
                _ => None,
            })
            .collect());
    }
    // A second elaboration of the same site reports the run's error once.
    let reported =
        |d: &yan_diag::Diagnostic| d.span == at && d.severity == yan_diag::Severity::Error;
    if cx.diags.len() == before && !cx.diags.iter().any(reported) {
        let item = it.kind.name().to_owned();
        cx.err(
            "E291",
            at,
            &item,
            yan_diag::message("E291.sequence_reflects_target", &[]),
        );
    }
    Ok(Vec::new())
}

/// The type parameters a stage-0 run in `it` has in scope: those of an impl with parameters,
/// whose `Self` names them (#2320 item 1a).
fn impl_tparams(it: &j::Item) -> Vec<j::TParam> {
    match &it.kind {
        j::ItemKind::Impl(i) => i.tparams.clone(),
        _ => Vec::new(),
    }
}

/// The span of a rewritten `x.(f)`, which is the field span of the place it became.
pub(crate) type Rewritten = std::collections::HashSet<Span>;

/// The elements of a non-reflecting `#for` sequence, run at stage 0 (RFC 0117 D1): the integers
/// the sequence yields when the body reads `target`, otherwise one `0` per element, since the
/// body then needs only the count. Empty after an error.
fn sequence(
    m: &j::Module,
    it: &j::Item,
    iter: &j::Expr,
    target: Option<&str>,
    cx: &mut Cx,
) -> R<Vec<i128>> {
    let at = iter.span;
    let ex = |kind| j::Expr {
        kind,
        span: at,
        paren: false,
    };
    let ints = j::Type::Named {
        path: vec!["List".to_owned()],
        args: vec![j::TArg::Type(j::Type::Named {
            path: vec!["i64".to_owned()],
            args: Vec::new(),
        })],
    };
    let var = target.unwrap_or("__e").to_owned();
    let elem = match target {
        Some(t) => ex(j::ExprKind::Name(t.into())),
        None => ex(j::ExprKind::Lit(j::Lit::Int("0".into()))),
    };
    let comp = ex(j::ExprKind::Comp {
        kind: j::CompKind::List,
        par: None,
        elem: Box::new(elem),
        value: None,
        target: vec![var],
        iter: Box::new(iter.clone()),
        cond: None,
    });
    let items = reachable(m, &[format!("{iter:?}")], |_| false);
    let run = Run {
        it,
        at,
        call: comp,
        ret: ints,
        items,
        callee: yan_diag::message("reflect.sequence", &[]),
        call_errors: false,
        tparams: impl_tparams(it),
    };
    let before = cx.diags.len();
    let ran = eval(m, run, cx)?;
    if let Some((Stage0::Value(y::ConstVal::List(xs)), _)) = ran {
        return Ok(xs
            .into_iter()
            .filter_map(|x| match x {
                y::ConstVal::Lit(y::Literal::Int(n)) => n.parse().ok(),
                _ => None,
            })
            .collect());
    }
    if cx.diags.len() == before {
        let item = it.kind.name().to_owned();
        cx.err("E340", at, &item, yan_diag::message("E340", &[]));
    }
    Ok(Vec::new())
}
