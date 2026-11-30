//! Reflected field access (RFC 0103 D6): in `x.(f)`, `f` is a stage-0 `FieldInfo`, and only its
//! `name` is read. A `#for f in fields` whose body writes `x.(f)` has its sequence run on the
//! stage-0 interpreter here; lowering unrolls the loop over the names and rewrites each `x.(f)`
//! to the ordinary place `x.name` before anything is checked.

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;
use yan_interp::Stage0;

use crate::lower::{stmt_exprs, sub_blocks, walk};
use crate::reify::{Run, eval, reachable};
use crate::{Cx, R};

/// Fills `cx.reflected` with the field names of every `#for` in `m` that reflects on its target.
pub(crate) fn expand(m: &j::Module, cx: &mut Cx) -> R<()> {
    for it in &m.items {
        let fns = match &it.kind {
            j::ItemKind::Func(f) => vec![f],
            j::ItemKind::Impl(i) => i.fns.iter().collect(),
            _ => continue,
        };
        for f in fns {
            if let Some(body) = &f.body {
                loops(m, it, &body.stmts, cx)?;
            }
        }
    }
    Ok(())
}

fn loops(m: &j::Module, it: &j::Item, stmts: &[j::Stmt], cx: &mut Cx) -> R<()> {
    for s in stmts {
        if let j::StmtKind::StageFor { target, iter, body } = &s.kind
            && !matches!(iter.kind, j::ExprKind::List(_))
            && reflects_on(body, target)
        {
            let names = names(m, it, iter, cx)?;
            cx.reflected.insert(iter.span, names);
        }
        for b in sub_blocks(s) {
            loops(m, it, b, cx)?;
        }
    }
    Ok(())
}

fn reflects_on(stmts: &[j::Stmt], target: &str) -> bool {
    stmts.iter().any(|s| {
        let mut found = false;
        for e in stmt_exprs(s) {
            walk(e, &mut |x| {
                found |= matches!(&x.kind, j::ExprKind::Reflect(_, f) if f == target);
            });
        }
        found || sub_blocks(s).into_iter().any(|b| reflects_on(b, target))
    })
}

/// The `name` of each `FieldInfo` of `iter`, read at stage 0; empty after an error.
fn names(m: &j::Module, it: &j::Item, iter: &j::Expr, cx: &mut Cx) -> R<Vec<String>> {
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
    let strs = named("List", vec![named("Str", Vec::new())]);
    // A lambda runs at stage 0 only inside a function, so the read is one.
    let name_of = ex(j::ExprKind::Lambda(
        vec!["f".into()],
        attr(name("f"), "name"),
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
        callee: "the sequence of this `#for`".into(),
        call_errors: true,
        tparams: Vec::new(),
    };
    let before = cx.diags.len();
    let ran = eval(m, run, cx)?;
    if let Some(Stage0::Value(y::ConstVal::List(xs))) = ran {
        return Ok(xs
            .into_iter()
            .filter_map(|x| match x {
                y::ConstVal::Lit(y::Literal::Str(s)) => Some(s),
                _ => None,
            })
            .collect());
    }
    if cx.diags.len() == before {
        let item = it.kind.name().to_owned();
        cx.err(
            "E291",
            at,
            &item,
            "the sequence of a `#for` that reflects on its target must be a `List[FieldInfo]` known at stage 0".into(),
        );
    }
    Ok(Vec::new())
}

/// The span of a rewritten `x.(f)`, which is the field span of the place it became.
pub(crate) type Rewritten = std::collections::HashSet<Span>;
