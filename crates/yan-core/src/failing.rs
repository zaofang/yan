//! Fail-transparent closures (4.6): the facts every pass shares.

use crate::ast::*;

/// Whether `b` fails or propagates outside a closure of its own.
pub fn raises(b: &Block) -> bool {
    b.stmts.iter().any(|s| match &s.kind {
        StmtKind::Fail(_) => true,
        StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
            matches!(rhs, Rhs::Propagate { .. })
        }
        StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
            raises(then) || els.as_ref().is_some_and(raises)
        }
        StmtKind::Match { arms, .. } => arms.iter().any(|(_, b)| raises(b)),
        StmtKind::Par { blocks, .. } => blocks.iter().any(raises),
        StmtKind::Loop { body, .. }
        | StmtKind::Jp { body, .. }
        | StmtKind::With { body, .. }
        | StmtKind::Deadline { body, .. }
        | StmtKind::ComptimeFor { body, .. }
        | StmtKind::Unsafe(body) => raises(body),
        _ => false,
    })
}

/// The members of the failure of a call that takes a failing closure: the callee's and the
/// closure's. A closure that admits every member of the callee keeps its own order.
pub fn call_fail<T: Clone + PartialEq>(callee: &[T], closure: &[T]) -> Vec<T> {
    if callee.iter().all(|m| closure.contains(m)) {
        return closure.to_vec();
    }
    let mut ms = callee.to_vec();
    ms.extend(closure.iter().filter(|m| !callee.contains(m)).cloned());
    ms
}

fn members(t: &Type) -> &[Type] {
    match t {
        Type::Union(ts) => ts,
        t => std::slice::from_ref(t),
    }
}

/// [`call_fail`] over `fail` types; `callee` is `None` for a function without `fail`.
pub fn call_fail_type(callee: Option<&Type>, closure: &Type) -> Type {
    let mut ms = call_fail(callee.map_or(&[][..], members), members(closure));
    if ms.len() == 1 {
        ms.remove(0)
    } else {
        Type::Union(ms)
    }
}
