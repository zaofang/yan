//! W814: a spin loop on an atomic that another plain `par` branch writes (6.5). A branch spins on
//! `a` when it loops on `a.load(..)` with an empty body; it writes `a` through `store`, `swap`,
//! `compare_exchange` or `fetch_*`. Calls to functions of the module are followed with the
//! arguments that name the same atomic.

use std::collections::{HashMap, HashSet};

use yan_diag::Span;
use yan_hir as j;

use crate::Cx;
use crate::blocks;
use crate::lower::{stmt_exprs, walk};

type Fns<'a> = HashMap<&'a str, &'a j::FuncDef>;
type Bound = HashMap<String, String>;

const DEPTH: usize = 3;

#[derive(Default)]
struct Summary {
    spins: Vec<(String, Span)>,
    writes: HashSet<String>,
}

fn writes_op(m: &str) -> bool {
    matches!(m, "store" | "swap" | "compare_exchange") || m.starts_with("fetch_")
}

fn resolve(bound: &Bound, n: &str) -> String {
    bound.get(n).cloned().unwrap_or_else(|| n.to_string())
}

fn method_on(e: &j::Expr) -> Option<(&str, &str)> {
    let j::ExprKind::Call(f, _) = &e.kind else {
        return None;
    };
    let j::ExprKind::Attr(b, m, _) = &f.kind else {
        return None;
    };
    let j::ExprKind::Name(n) = &b.kind else {
        return None;
    };
    Some((n, m))
}

fn idle(body: &[j::Stmt]) -> bool {
    body.iter().all(|s| match &s.kind {
        j::StmtKind::Pass => true,
        j::StmtKind::Expr(e) => matches!(&e.kind, j::ExprKind::Call(f, _)
            if matches!(&f.kind, j::ExprKind::Name(n) if n == "spin_loop" || n == "yield_now")),
        _ => false,
    })
}

fn summarize(stmts: &[j::Stmt], fns: &Fns, bound: &Bound, depth: usize, out: &mut Summary) {
    for s in stmts {
        if let j::StmtKind::While { cond, body, .. } = &s.kind
            && idle(body)
        {
            walk(cond, &mut |e| {
                if let Some((n, "load")) = method_on(e) {
                    out.spins.push((resolve(bound, n), s.span));
                }
            });
        }
        for e in stmt_exprs(s) {
            walk(e, &mut |e| {
                if let Some((n, m)) = method_on(e)
                    && writes_op(m)
                {
                    out.writes.insert(resolve(bound, n));
                }
                let j::ExprKind::Call(f, args) = &e.kind else {
                    return;
                };
                let j::ExprKind::Name(callee) = &f.kind else {
                    return;
                };
                let Some(def) = fns.get(callee.as_str()).filter(|_| depth < DEPTH) else {
                    return;
                };
                let names = def.params.iter().filter_map(|p| match p {
                    j::Param::Value { name, .. } => Some(name),
                    _ => None,
                });
                let inner: Bound = names
                    .zip(args)
                    .filter_map(|(p, a)| match &a.kind {
                        j::ArgKind::Expr(j::Expr {
                            kind: j::ExprKind::Name(n),
                            ..
                        }) => Some((p.clone(), resolve(bound, n))),
                        _ => None,
                    })
                    .collect();
                if let Some(b) = &def.body {
                    summarize(&b.stmts, fns, &inner, depth + 1, out);
                }
            });
        }
        for b in blocks::children(s) {
            summarize(b, fns, bound, depth, out);
        }
    }
}

fn par_blocks<'a>(stmts: &'a [j::Stmt], found: &mut Vec<&'a [j::Stmt]>) {
    for s in stmts {
        if let j::StmtKind::Par {
            concurrent: false,
            body: j::ParBody::Block(b),
            ..
        } = &s.kind
        {
            found.push(b);
        }
        for c in blocks::children(s) {
            par_blocks(c, found);
        }
    }
}

pub(crate) fn check(items: &[j::Item], cx: &mut Cx) {
    let fns: Fns = blocks::funcs(items).map(|f| (f.name.as_str(), f)).collect();
    for f in fns.values() {
        let Some(body) = &f.body else { continue };
        let mut pars = Vec::new();
        par_blocks(&body.stmts, &mut pars);
        for branches in pars {
            let sums: Vec<Summary> = branches
                .iter()
                .map(|s| {
                    let mut out = Summary::default();
                    summarize(std::slice::from_ref(s), &fns, &Bound::new(), 0, &mut out);
                    out
                })
                .collect();
            for (i, a) in sums.iter().enumerate() {
                for (atom, at) in &a.spins {
                    let written = sums
                        .iter()
                        .enumerate()
                        .any(|(k, b)| k != i && b.writes.contains(atom));
                    if written {
                        cx.warn(
                            "W814",
                            *at,
                            &f.name,
                            format!(
                                "`par` branch spins on `{atom}`, which another branch writes; \
                                 plain `par` gives no forward progress to the writer"
                            ),
                        );
                    }
                }
            }
        }
    }
}
