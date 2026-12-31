//! The statement blocks nested in a statement, for the passes that walk a body (#3175).

use super::{stmt_exprs, walk};
use yan_hir as j;

/// The blocks of the block-form fallbacks in `e`, which `walk` leaves to its caller.
pub(crate) fn fallback_blocks(e: &j::Expr) -> Vec<&[j::Stmt]> {
    bound_fallback_blocks(e)
        .into_iter()
        .map(|(_, b)| b)
        .collect()
}

/// [`fallback_blocks`], each with the name of the failure it binds.
pub(crate) fn bound_fallback_blocks(e: &j::Expr) -> Vec<(Option<&str>, &[j::Stmt])> {
    let mut out = Vec::new();
    walk(e, &mut |x| {
        if let j::ExprKind::Fallback(_, fb) = &x.kind
            && let j::Fallback::Block(n, b) = &**fb
        {
            out.push((n.as_deref(), b.as_slice()));
        }
    });
    out
}

/// The statement blocks nested in a statement: its own blocks, then the blocks of the
/// block-form fallbacks in its expressions (#3175).
pub(crate) fn sub_blocks(s: &j::Stmt) -> Vec<&[j::Stmt]> {
    let mut out = own_blocks(s);
    out.extend(stmt_exprs(s).into_iter().flat_map(fallback_blocks));
    out
}

/// The blocks a statement is written with.
pub(crate) fn own_blocks(s: &j::Stmt) -> Vec<&[j::Stmt]> {
    use j::StmtKind as K;
    match &s.kind {
        K::If { arms, els } => arms
            .iter()
            .map(|(_, b)| b.stmts.as_slice())
            .chain(els.iter().map(|b| b.stmts.as_slice()))
            .collect(),
        K::While { body, .. }
        | K::For { body, .. }
        | K::Unsafe(body)
        | K::StageFor { body, .. } => vec![body],
        K::StageIf { then, els, .. } => std::iter::once(then.as_slice())
            .chain(els.iter().map(Vec::as_slice))
            .collect(),
        K::Match { cases, .. } => cases.iter().map(|c| c.body.stmts.as_slice()).collect(),
        K::With { body, .. } => vec![&body.stmts],
        K::Par { body, .. } => match body {
            j::ParBody::Block(b) => vec![b],
            j::ParBody::For { body, .. } => vec![body],
        },
        K::Select(arms) => arms.iter().map(|a| a.body.stmts.as_slice()).collect(),
        _ => Vec::new(),
    }
}
