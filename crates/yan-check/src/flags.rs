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

/// The flag a statement sets and to what, if it is `f = true` or `f = false`.
pub(crate) fn flag_set(s: &Stmt) -> Option<(&Name, bool)> {
    match &s.kind {
        StmtKind::Assign {
            place: Place { root, projs, .. },
            rhs: Rhs::Atom(Atom::Lit(Literal::Bool(b), _)),
            ..
        } if projs.is_empty() => Some((root, *b)),
        _ => None,
    }
}

/// Each flagged local of a body to its flag. Closure bodies are left to their own call.
/// `c` is the module's [`own::ctors`], which says which locals are copy and so carry no flag.
///
/// Locals declared together form a group: a function's or join point's owned parameters, or the
/// owned names one pattern binds ([`owned_binders`]), in order. The run of flag declarations that
/// follows a group guards its last names, one each and in order, which drop elaboration keeps
/// true by flagging every name of a group after its first flagged one ([`flag_suffix`]).
pub fn drop_flags(c: &own::Ctors, params: &[Param], body: &Block) -> HashMap<Name, Name> {
    let mut out = HashMap::new();
    walk(c, owned_params(c, params), body, &mut out);
    out
}

/// [`drop_flags`] of the body of the closure literal `c`, whose group on entry is its owned
/// parameters followed by `entry`, the captures it owns on entry ([`own::entry_captures`]).
pub fn closure_drop_flags(
    k: &own::Ctors,
    c: &Closure,
    entry: &[(Name, Type)],
) -> HashMap<Name, Name> {
    let mut group = owned_params(k, &c.params);
    group.extend(entry.iter().filter(|(_, t)| !k.is_copy(t)).map(|(n, _)| n));
    let mut out = HashMap::new();
    walk(k, group, &c.body, &mut out);
    out
}

/// The names of `group` that need a flag when `flagged` says which already have one: every
/// name after the first flagged one, so that the flags follow the group as [`drop_flags`]
/// reads them.
pub fn flag_suffix<N: AsRef<str>>(group: &[N], flagged: impl Fn(&str) -> bool) -> &[N] {
    match group.iter().position(|n| flagged(n.as_ref())) {
        Some(i) => &group[i + 1..],
        None => &[],
    }
}

fn walk<'a>(c: &own::Ctors, mut group: Vec<&'a Name>, b: &'a Block, out: &mut HashMap<Name, Name>) {
    let mut i = 0;
    while i < b.stmts.len() {
        let run: Vec<&Name> = b.stmts[i..].iter().map_while(is_flag_init).collect();
        if !run.is_empty() {
            let m = run.len().min(group.len());
            for (x, f) in group[group.len() - m..].iter().zip(&run) {
                out.insert((*x).clone(), (*f).clone());
            }
            group.clear();
            i += run.len();
            continue;
        }
        let s = &b.stmts[i];
        i += 1;
        // The flags of what the group's statement moved are cleared before its own begin.
        if flag_set(s).is_some() {
            continue;
        }
        group.clear();
        match &s.kind {
            StmtKind::Let { pat, ty, rhs, .. } if !matches!(rhs, Rhs::Proj(_)) => {
                group = owned_binders(c, pat, ty)
                    .into_iter()
                    .map(|(n, _)| n)
                    .collect();
            }
            StmtKind::Jp { params, body, .. } => walk(c, owned_params(c, params), body, out),
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                walk(c, Vec::new(), then, out);
                if let Some(e) = els {
                    walk(c, Vec::new(), e, out);
                }
            }
            StmtKind::Match { arms, .. } => {
                arms.iter().for_each(|(_, a)| walk(c, Vec::new(), a, out));
            }
            StmtKind::Par { blocks, .. } => blocks.iter().for_each(|a| walk(c, Vec::new(), a, out)),
            StmtKind::Loop { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::ComptimeFor { body, .. }
            | StmtKind::Unsafe(body) => walk(c, Vec::new(), body, out),
            _ => {}
        }
    }
}

/// The owned (non-copy) names `p` binds against `ty`, with their types, in pattern order.
pub fn owned_binders<'a>(c: &own::Ctors, p: &'a Pat, ty: &'a Type) -> Vec<(&'a Name, &'a Type)> {
    let mut out = Vec::new();
    binders(c, p, ty, &mut out);
    out
}

fn binders<'a>(c: &own::Ctors, p: &'a Pat, ty: &'a Type, out: &mut Vec<(&'a Name, &'a Type)>) {
    match (p, ty) {
        (Pat::Bind(n), _) if !c.is_copy(ty) => out.push((n, ty)),
        (Pat::Tuple(ps), Type::Tuple(ts)) if ps.len() == ts.len() => {
            ps.iter().zip(ts).for_each(|(p, t)| binders(c, p, t, out));
        }
        _ => {}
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
pub fn flagged_drop<'a>(k: &'a StmtKind, flags: &HashMap<Name, Name>) -> Option<&'a Dropped> {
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
                kind: StmtKind::Drop(d),
                ..
            },
        ] if flags.get(&d.name) == Some(f) => Some(d),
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
