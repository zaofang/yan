//! Tuple targets as yan-elab expands them, raised back to `a, b = v` (Law 1, 16.5).

use super::*;

/// The name a discarded component stands for in [`destructured`]'s result.
const DISCARD: &str = "_";

/// `a, b = v` as elaboration expands it: temporaries for `v._0`, `v._1`, ..., then one
/// binding per name, or `let _ = t` for a discarded component (8.1, 4.2, #2693). Returns the
/// names, `_` for a discard, and how many statements that took.
pub(super) fn destructured(v: &str, ss: &[y::Stmt]) -> (Vec<String>, usize) {
    let field_of = |s: &y::Stmt| match &s.kind {
        y::StmtKind::Let {
            pat: y::Pat::Bind(t),
            rhs: y::Rhs::Proj(p),
            ..
        } if generated(t)
            && p.root == v
            && matches!(p.projs.as_slice(), [y::Proj::Field(f, _)] if f.starts_with('_')) =>
        {
            Some(t.clone())
        }
        _ => None,
    };
    let temps: Vec<String> = ss.iter().map_while(field_of).collect();
    let n = temps.len();
    let names: Option<Vec<String>> = temps
        .iter()
        .zip(ss.get(n..2 * n).unwrap_or_default())
        .map(|(t, s)| {
            let y::StmtKind::Let { pat, rhs, .. } = &s.kind else {
                return None;
            };
            let reads = match rhs {
                y::Rhs::Atom(y::Atom::Name(a, _)) => a == t,
                y::Rhs::Move(p) => p.root == *t && p.projs.is_empty(),
                _ => false,
            };
            match pat {
                y::Pat::Bind(b) if reads => Some(b.clone()),
                y::Pat::Wild if reads => Some(DISCARD.to_owned()),
                _ => None,
            }
        })
        .collect();
    match names {
        Some(ns) if n > 0 && ns.len() == n => (ns, 2 * n),
        _ => (Vec::new(), 0),
    }
}

/// The tuple target `a, _, c` for [`destructured`]'s names: a discard is the `_` target, never a
/// name (#2695).
pub(super) fn tuple_target(names: &[String]) -> Expr {
    e(ExprKind::Tuple(
        names
            .iter()
            .map(|n| match n.as_str() {
                DISCARD => e(ExprKind::Wild),
                n => name(n),
            })
            .collect(),
    ))
}
