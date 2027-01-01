//! Whether control reaches the statement after a list of HIR statements, under the stage-0 names
//! a lowering holds (#3361, #3407). A `#if` takes the branch its condition selects, and a `#for`
//! over a literal list follows its copies: a bare `break` or `continue` in a copy is the staged
//! loop's own (RFC 0117 D4), and a copy that leaves an enclosing runtime loop on every path ends
//! it. Where a stage-0 value does not fold here, control is taken to go each way that it can, so a
//! join keeps the loans of that path.

use super::{Sv, fold};
use super::{fallback_blocks, falls_through, stmt_exprs, sub_blocks};
use yan_hir as j;

/// Whether control can reach the statement after `stmts`: no statement of it returns, fails or
/// jumps out with `break` or `continue` on every path.
pub(crate) fn reaches_end(stmts: &[j::Stmt], stage: &[(String, Sv)]) -> bool {
    exits(stmts, stage).end
}

/// Whether control can reach the statement after `s`, with no stage-0 names in scope.
pub(crate) fn continues(s: &j::Stmt) -> bool {
    exits_stmt(s, &[]).end
}

/// Where control can go from statements: past their end, or to a bare `break` or `continue`.
#[derive(Clone, Copy, Default)]
struct Exits {
    end: bool,
    brk: bool,
    cont: bool,
}

impl Exits {
    fn or(self, o: Exits) -> Exits {
        Exits {
            end: self.end || o.end,
            brk: self.brk || o.brk,
            cont: self.cont || o.cont,
        }
    }
}

fn exits(stmts: &[j::Stmt], stage: &[(String, Sv)]) -> Exits {
    let mut out = Exits::default();
    for s in stmts {
        let e = exits_stmt(s, stage);
        out.brk |= e.brk;
        out.cont |= e.cont;
        if !e.end {
            return out;
        }
    }
    out.end = true;
    out
}

fn exits_stmt(s: &j::Stmt, stage: &[(String, Sv)]) -> Exits {
    use j::StmtKind as K;
    let of = |b: &[j::Stmt]| exits(b, stage);
    let any =
        |bs: &mut dyn Iterator<Item = &[j::Stmt]>| bs.map(of).fold(Exits::default(), Exits::or);
    match &s.kind {
        K::Break => Exits {
            brk: true,
            ..Exits::default()
        },
        K::Continue => Exits {
            cont: true,
            ..Exits::default()
        },
        K::BreakTo(_) | K::ContinueTo(_) => Exits::default(),
        K::If { arms, els } => {
            let e = any(&mut arms.iter().map(|(_, b)| &b.stmts[..]));
            match els {
                Some(b) => e.or(of(&b.stmts)),
                None => Exits { end: true, ..e },
            }
        }
        K::Match { cases, .. } => any(&mut cases.iter().map(|c| &c.body.stmts[..])),
        K::Select(arms) => any(&mut arms.iter().map(|a| &a.body.stmts[..])),
        K::With { body, .. } => of(&body.stmts),
        K::Unsafe(b) => of(b),
        K::StageIf { cond, then, els } => match fold(cond, stage) {
            Some(Sv::Bool(true)) => of(then),
            Some(Sv::Bool(false)) => els.as_deref().map_or(
                Exits {
                    end: true,
                    ..Exits::default()
                },
                of,
            ),
            // The stage-0 evaluator has the value, and one of the branches is taken.
            _ => of(then).or(els.as_deref().map_or(
                Exits {
                    end: true,
                    ..Exits::default()
                },
                of,
            )),
        },
        K::StageFor { target, iter, body } => Exits {
            end: stage_for_ends(target, iter, body, stage),
            ..escaping(s)
        },
        _ => Exits {
            end: falls_through(std::slice::from_ref(s)),
            ..escaping(s)
        },
    }
}

/// Whether a `#for` reaches the statement after it: its list is empty, a copy reaches its own
/// `break`, or every copy before the last and the last reach their end or `continue`.
fn stage_for_ends(target: &str, iter: &j::Expr, body: &[j::Stmt], stage: &[(String, Sv)]) -> bool {
    // A reflected or computed sequence is known only to the lowering.
    let j::ExprKind::List(xs) = &iter.kind else {
        return true;
    };
    let mut stage = stage.to_vec();
    for x in xs {
        let Some(v) = fold(x, &stage) else {
            return true;
        };
        stage.push((target.to_string(), v));
        let e = exits(body, &stage);
        stage.pop();
        if e.brk {
            return true;
        }
        if !(e.end || e.cont) {
            return false;
        }
    }
    true
}

/// The bare `break` and `continue` in the blocks of `s` that leave `s` itself.
fn escaping(s: &j::Stmt) -> Exits {
    let blocks = leaving(s);
    Exits {
        end: false,
        brk: blocks.iter().any(|b| bare(b, true)),
        cont: blocks.iter().any(|b| bare(b, false)),
    }
}

/// The blocks of `s` whose bare `break` or `continue` leaves `s`: all but a loop's own body,
/// whose jumps are the loop's.
fn leaving(s: &j::Stmt) -> Vec<&[j::Stmt]> {
    use j::StmtKind as K;
    match &s.kind {
        K::While { .. } | K::For { .. } | K::StageFor { .. } => stmt_exprs(s)
            .into_iter()
            .flat_map(fallback_blocks)
            .collect(),
        _ => sub_blocks(s),
    }
}

/// Whether `stmts` hold a bare `break` (`brk`) or `continue` that leaves them.
fn bare(stmts: &[j::Stmt], brk: bool) -> bool {
    use j::StmtKind as K;
    stmts.iter().any(|s| match &s.kind {
        K::Break => brk,
        K::Continue => !brk,
        _ => leaving(s).into_iter().any(|b| bare(b, brk)),
    })
}
