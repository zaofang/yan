//! The drop-flag pattern of 5.3: a `var _dN: bool = true` right after the declaration of the
//! local it guards (R770). Which local each flag guards, for the passes after the check.

use std::collections::HashMap;

use yan_core::ast::*;

use crate::own;

pub(crate) fn is_flag_init(s: &Stmt) -> Option<&Name> {
    match &s.kind {
        StmtKind::Let {
            pat: Pat::Bind(f),
            rhs: Rhs::Atom(Atom::Lit(Literal::Bool(true), _)),
            ..
        } if f.starts_with("_d") => Some(f),
        _ => None,
    }
}

/// Each flagged local of a body to its flag. Closure bodies are left to their own call.
/// `c` is the module's [`own::ctors`], which says which locals are copy and so carry no flag.
pub fn drop_flags(c: &own::Ctors, params: &[Param], body: &Block) -> HashMap<Name, Name> {
    let mut out = HashMap::new();
    walk(c, owned_params(c, params).last().copied(), body, &mut out);
    out
}

fn walk<'a>(
    c: &own::Ctors,
    mut last: Option<&'a Name>,
    b: &'a Block,
    out: &mut HashMap<Name, Name>,
) {
    for s in &b.stmts {
        if let Some(f) = is_flag_init(s) {
            if let Some(x) = last.take() {
                out.insert(x.clone(), f.clone());
            }
            continue;
        }
        last = None;
        match &s.kind {
            StmtKind::Let { pat, ty, rhs, .. } if !matches!(rhs, Rhs::Proj(_)) => {
                last = last_decl(c, pat, ty);
            }
            StmtKind::Jp { params, body, .. } => {
                let owned = owned_params(c, params);
                walk(c, owned.last().copied(), body, out);
            }
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                walk(c, None, then, out);
                if let Some(e) = els {
                    walk(c, None, e, out);
                }
            }
            StmtKind::Match { arms, .. } => arms.iter().for_each(|(_, a)| walk(c, None, a, out)),
            StmtKind::Par { blocks, .. } => blocks.iter().for_each(|a| walk(c, None, a, out)),
            StmtKind::Loop { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::ComptimeFor { body, .. }
            | StmtKind::Unsafe(body) => walk(c, None, body, out),
            _ => {}
        }
    }
}

/// The last non-copy name `p` declares.
fn last_decl<'a>(c: &own::Ctors, p: &'a Pat, ty: &Type) -> Option<&'a Name> {
    match (p, ty) {
        (Pat::Bind(n), _) if !c.is_copy(ty) => Some(n),
        (Pat::Tuple(ps), Type::Tuple(ts)) if ps.len() == ts.len() => ps
            .iter()
            .zip(ts)
            .rev()
            .find_map(|(p, t)| last_decl(c, p, t)),
        _ => None,
    }
}

pub(crate) fn owned_params<'a>(c: &own::Ctors, params: &'a [Param]) -> Vec<&'a Name> {
    params
        .iter()
        .filter_map(|p| match p {
            Param::Value {
                conv: Conv::Sink,
                name,
                ty,
                ..
            } if !c.is_copy(ty) => Some(name),
            _ => None,
        })
        .collect()
}

/// The flag-guarded cleanup emitted by drop elaboration.
pub fn flagged_drop<'a>(k: &'a StmtKind, flags: &HashMap<Name, Name>) -> Option<&'a Name> {
    let StmtKind::If {
        cond: Atom::Name(f, _),
        then,
        els: None,
    } = k
    else {
        return None;
    };
    match then.stmts.as_slice() {
        [
            Stmt {
                kind: StmtKind::Drop(n),
                ..
            },
        ] if flags.get(n) == Some(f) => Some(n),
        _ => None,
    }
}

/// At the start of a return's trailing cleanup, give the return value to its postconditions.
/// A return without cleanup is checked at the return itself.
pub fn return_check_at<'a>(
    b: &'a Block,
    i: usize,
    flags: &HashMap<Name, Name>,
) -> Option<&'a Atom> {
    let cleanup =
        |s: &Stmt| matches!(s.kind, StmtKind::Drop(_)) || flagged_drop(&s.kind, flags).is_some();
    if i > 0 && cleanup(&b.stmts[i - 1]) {
        return None;
    }
    match &b.stmts[i..].iter().find(|s| !cleanup(s))?.kind {
        StmtKind::Ret(a) => Some(a),
        _ => None,
    }
}
