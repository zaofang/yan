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

/// The failure of the closure `c` bound at the type `ty` in a function failing with `around`,
/// when it is fail-transparent: bound at a function type without `fail`, it fails with its own
/// `fail` type, or with `around` when it has none and raises.
pub fn transparent(ty: &Type, c: &Closure, around: Option<&Type>) -> Option<Type> {
    if matches!(ty, Type::Fn(ft) if ft.fail.is_some()) {
        return None;
    }
    match &c.fail {
        Some(e) => Some(e.clone()),
        None if raises(&c.body) => around.cloned(),
        None => None,
    }
}

/// The local whose closure `rhs` holds unchanged: `Some { value: f }`, the form a std
/// function's optional closure parameter (`key=`) receives. The value fails as `f` does, so a
/// call that takes it takes a failing closure (R1173).
pub fn carried(rhs: &Rhs) -> Option<&str> {
    match rhs {
        Rhs::Ctor(Ctor::Named { path, fields, .. })
            if matches!(path.as_slice(), [s] if s == "Some")
                && let [(field, Atom::Name(f, _))] = fields.as_slice()
                && field == "value" =>
        {
            Some(f)
        }
        _ => None,
    }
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
