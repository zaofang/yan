//! The names a function body calls, the edges std-body discovery follows.

use std::collections::HashSet;

use yan_hir as j;

use crate::lower::{lenient_py::is_formatted_template, stmt_exprs, sub_blocks, walk};

pub(crate) fn callees(stmts: &[j::Stmt], out: &mut HashSet<String>) {
    for s in stmts {
        // A streaming `par for` is a call on the `sched` handler (RFC 0145 D4, `par_each.rs`).
        if let j::StmtKind::Par {
            concurrent: c,
            body: j::ParBody::For { .. },
            ..
        } = &s.kind
        {
            out.insert(yan_core::std_call::PAR_EACH[usize::from(*c)].into());
        }
        for e in stmt_exprs(s) {
            expr_callees(e, out);
        }
        for b in sub_blocks(s) {
            callees(b, out);
        }
    }
}

/// The callees of a body, contracts included: a `post all(...)` calls `all` too.
pub(crate) fn body_callees(b: &j::Body, out: &mut HashSet<String>) {
    callees(&b.stmts, out);
    for c in &b.contracts {
        match c {
            j::Contract::Pre(e) | j::Contract::Post(e) | j::Contract::Decreases(e) => {
                expr_callees(e, out);
            }
            j::Contract::Cost { steps, alloc } => {
                for e in steps.iter().chain(alloc) {
                    expr_callees(e, out);
                }
            }
            j::Contract::Ex { expr, with, .. } => {
                expr_callees(expr, out);
                for (_, e) in with {
                    expr_callees(e, out);
                }
            }
        }
    }
}

fn expr_callees(e: &j::Expr, out: &mut HashSet<String>) {
    walk(e, &mut |e| {
        if matches!(e.kind, j::ExprKind::Binary("**", ..))
            || matches!(&e.kind, j::ExprKind::Call(f, _) if matches!(&f.kind, j::ExprKind::Name(n) if n == "pow"))
        {
            out.insert("std.prelude.int_pow".into());
            out.insert("std.prelude.bigint_pow".into());
        }
        // `abs(x)` of a `bigint` (R1445), also as `math.abs` and `math.fabs`, which the lenient
        // reader reads as `abs` (N39).
        if matches!(&e.kind, j::ExprKind::Call(f, _) if matches!(&f.kind,
            j::ExprKind::Name(n) | j::ExprKind::Attr(_, n, _) if n == "abs" || n == "fabs"))
        {
            out.insert("std.prelude.bigint_abs".into());
        }
        if is_formatted_template(e)
            || matches!(&e.kind, j::ExprKind::FStr { pieces, .. }
                if pieces.iter().any(|p| matches!(p, j::FPiece::Expr(_, Some(_)))))
        {
            out.insert("std.prelude.fmt_pad".into());
            out.insert("std.prelude.fmt_num".into());
            out.insert("std.prelude.fmt_radix".into());
            out.insert("std.prelude.fmt_cut".into());
        }
        // A `par` comprehension is a call on the `sched` handler (RFC 0145 D3, `par_map.rs`).
        if let j::ExprKind::Comp { par: Some(c), .. } = &e.kind {
            out.insert(yan_core::std_call::PAR_FOR[usize::from(*c)].into());
            out.insert(yan_core::std_call::PAR_FOR_KEEP.into());
        }
        // `x in v` of a view is the view's `contains` (R494).
        if matches!(e.kind, j::ExprKind::Compare("in" | "not in", ..)) {
            out.insert("contains".into());
        }
        if let j::ExprKind::Call(f, args) = &e.kind {
            match &f.kind {
                j::ExprKind::Name(n) | j::ExprKind::Attr(_, n, _) => {
                    // N34 reads `xs.pop(i)` as `remove_at` and `d.pop(k)` as `remove`.
                    if n == "pop" && args.len() == 1 {
                        out.insert("remove_at".into());
                        out.insert("remove".into());
                    }
                    // `max(xs)` lowers to the iterator's `max_nonempty` (R658).
                    if n == "min" || n == "max" {
                        out.insert(format!("{n}_nonempty"));
                    }
                    // `v.reduce_max()` of a vector takes the larger of two lanes (11.3).
                    if let "reduce_min" | "reduce_max" = n.as_str() {
                        out.insert(n["reduce_".len()..].into());
                    }
                    // N34 and N35 read `findall` as `find_all_text` (RFC 0196 D1).
                    if n == yan_hir::raise::lenient::FIND_ALL_TEXT {
                        out.insert("find_all_text".into());
                    }
                    // `log.info(...)` and its siblings lower to std.log's `event` (17.3).
                    if matches!(&f.kind, j::ExprKind::Attr(..))
                        && matches!(n.as_str(), "debug" | "info" | "warn" | "error")
                    {
                        out.insert("std.log.event".into());
                    }
                    // N37 may collect an `iter` from a source.
                    if matches!(n.as_str(), "chars" | "iter" | "graphemes" | "list") {
                        out.insert("collect".into());
                    }
                    out.insert(n.clone());
                }
                _ => {}
            }
        }
    });
}
