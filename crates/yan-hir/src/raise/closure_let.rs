//! The written type of a `let` that binds a closure, for an item without marks (#2807). A
//! closure bound with a type fails on its own (RFC 0109): its callers handle the failure with
//! `?`, `try` or `else`, and it can be passed as a value. Bound without one, the `?` in its body
//! passes the failure to the enclosing function and a call of it cannot fail. So raise keeps the
//! type wherever the item shows the closure was bound with one.

use super::*;

/// Whether the closure `c` bound to `n`, before statements `rest`, was bound with a written type:
/// it declares a failure, or `n` is called with `?` or `try`, or used as a value (`values`).
pub(super) fn typed(n: &str, c: &y::Closure, rest: &[y::Stmt], values: usize) -> bool {
    c.fail.is_some() || values > 0 || rest.iter().any(|s| handled(n, s))
}

/// Whether statement `s`, or one nested in it, calls `n` with `?` or `try`.
fn handled(n: &str, s: &y::Stmt) -> bool {
    use y::StmtKind as K;
    let rhs = |r: &y::Rhs| match r {
        y::Rhs::Try(c) | y::Rhs::Propagate { call: c, .. } => c.path == [n],
        y::Rhs::Closure(c) => c.body.stmts.iter().any(|s| handled(n, s)),
        _ => false,
    };
    let block = |b: &y::Block| b.stmts.iter().any(|s| handled(n, s));
    match &s.kind {
        K::Let { rhs: r, .. } | K::Assign { rhs: r, .. } | K::Rhs(r) => rhs(r),
        K::If { then, els, .. } | K::ComptimeIf { then, els, .. } => {
            block(then) || els.as_ref().is_some_and(block)
        }
        K::Match { arms, .. } => arms.iter().any(|(_, b)| block(b)),
        K::Loop { body, .. }
        | K::Jp { body, .. }
        | K::With { body, .. }
        | K::Deadline { body, .. }
        | K::ComptimeFor { body, .. }
        | K::Unsafe(body) => block(body),
        K::Par { blocks, .. } => blocks.iter().any(block),
        _ => false,
    }
}
