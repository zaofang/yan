//! Where `main_thread` may be bound (RFC 0135 D5): only as `with sched = main_thread()` in the
//! body of `main`, outside any `par` block, `par for` body or closure, where the root task runs.
//! Any other call is E921, so the scope is found where E708 finds a handler: at a direct call.

use crate::lower::{stmt_exprs, sub_blocks, walk};
use crate::{Cx, j};
use yan_diag::Span;

pub(crate) fn check(it: &j::Item, cx: &mut Cx) {
    let (j::ItemKind::Func(f) | j::ItemKind::Lemma(f) | j::ItemKind::Sub(f)) = &it.kind else {
        return;
    };
    let Some(body) = &f.body else { return };
    let mut bad = Vec::new();
    stmts(
        &body.stmts,
        crate::package::own_name(&f.name) == "main",
        &mut bad,
    );
    for at in bad {
        cx.err(
            "E921",
            at,
            &f.name,
            yan_diag::message("E921.main_thread", &[]),
        );
    }
}

fn is_main_thread(e: &j::Expr) -> bool {
    matches!(&e.kind, j::ExprKind::Call(f, args)
        if args.is_empty() && matches!(&f.kind, j::ExprKind::Name(n) if n == "main_thread"))
}

fn stmts(ss: &[j::Stmt], root: bool, bad: &mut Vec<Span>) {
    for s in ss {
        let bound = match &s.kind {
            j::StmtKind::With {
                kind: j::WithKind::Bind(name, h),
                ..
            } if name == "sched" && is_main_thread(h) => Some(h),
            _ => None,
        };
        if let Some(h) = bound
            && !root
        {
            bad.push(h.span);
        }
        for e in stmt_exprs(s) {
            walk(e, &mut |x| {
                if is_main_thread(x) && !bound.is_some_and(|h| std::ptr::eq(h, x)) {
                    bad.push(x.span);
                }
            });
        }
        let root = root && !matches!(s.kind, j::StmtKind::Par { .. });
        for b in sub_blocks(s) {
            stmts(b, root, bad);
        }
    }
}
