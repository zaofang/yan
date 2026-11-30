//! Which statements can complete, that is pass control to the statement after them (RFC 0133 D3).

use yan_hir as j;

use super::{breaks, is_hole, sub_blocks};

/// Whether control can leave `s` to the statement after it.
pub(super) fn completes(s: &j::Stmt) -> bool {
    use j::StmtKind as K;
    match &s.kind {
        K::Return(_)
        | K::Fail(_)
        | K::Become(_)
        | K::Unreachable
        | K::Break
        | K::Continue
        | K::BreakTo(_)
        | K::ContinueTo(_) => false,
        K::If {
            arms,
            els: Some(els),
        } => arms.iter().any(|(_, b)| block(&b.stmts)) || block(&els.stmts),
        K::Match { cases, .. } => cases.iter().any(|c| block(&c.body.stmts)),
        K::Select(arms) => arms.iter().any(|a| block(&a.body.stmts)),
        K::With { body, .. } => block(&body.stmts),
        K::Unsafe(b) => block(b),
        K::While { cond, body, .. } => {
            !matches!(cond.kind, j::ExprKind::Lit(j::Lit::Bool(true))) || breaks(body)
        }
        _ => true,
    }
}

/// Whether control can leave the end of `stmts`.
fn block(stmts: &[j::Stmt]) -> bool {
    stmts.iter().all(completes)
}

/// Whether control can leave the end of `stmts` without a `return`, `fail` or `become`; a body
/// that ends in a hole is unfinished, not falling through.
pub(super) fn falls_through(stmts: &[j::Stmt]) -> bool {
    !stmts.last().is_some_and(is_hole) && block(stmts)
}

/// For each block in `stmts` with unreachable statements, in source order: the statement that
/// does not complete, the first unreachable one after it, and the block's last statement.
pub(super) fn unreachable(stmts: &[j::Stmt]) -> Vec<Dead<'_>> {
    let mut out = Vec::new();
    walk(stmts, false, &mut out);
    out
}

pub(super) type Dead<'a> = (&'a j::Stmt, &'a j::Stmt, &'a j::Stmt);

/// `branches` is set for a `par:` block, whose statements are branches, not a sequence.
fn walk<'a>(stmts: &'a [j::Stmt], branches: bool, out: &mut Vec<Dead<'a>>) {
    for (i, s) in stmts.iter().enumerate() {
        let par = matches!(
            &s.kind,
            j::StmtKind::Par {
                body: j::ParBody::Block(_),
                ..
            }
        );
        for b in sub_blocks(s) {
            walk(b, par, out);
        }
        if !branches
            && !completes(s)
            && let (Some(dead), Some(last)) = (stmts.get(i + 1), stmts.last())
        {
            out.push((s, dead, last));
            return;
        }
    }
}

impl super::Lower<'_, '_, '_> {
    /// The unreachable-code lint: once per block, at the first statement no path reaches, with a
    /// fix that deletes it and the rest of the block when they fill whole lines.
    pub(super) fn unreachable_code(&mut self, stmts: &[j::Stmt]) {
        for (stop, dead, last) in unreachable(stmts) {
            let item = self.item.clone();
            self.cx.warn(
                UNREACHABLE,
                dead.span,
                &item,
                yan_diag::message("W8UR", &[]),
            );
            self.cx
                .label(stop.span, &yan_diag::message("W8UR.stop", &[]));
            let line = self.cx.src.split('\n').nth(dead.span.line as usize - 1);
            let starts_line =
                line.is_some_and(|l| l.len() - l.trim_start().len() + 1 == dead.span.col as usize);
            if starts_line {
                self.cx.fix_remove_lines(
                    yan_diag::Applicability::Auto,
                    &yan_diag::message("W8UR.fix", &[]),
                    dead.span.line,
                    last.span.line,
                );
            }
        }
    }
}

/// Placeholder until RFC 0133 is accepted and the code is numbered.
const UNREACHABLE: &str = "W8UR";
