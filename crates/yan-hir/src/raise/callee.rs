//! A call of a function value (#4461). Elaboration binds a callee that is not a name, as `fs[i]`
//! in `fs[i](5)` or `make()` in `make()(5)`, to a temporary and calls the temporary by its
//! one-segment path, `_t4(let 5)`. The callee is then a read of that temporary like any argument,
//! so the use counts, the source order of effects and the printed call all take it from here.

use super::*;

/// The temporary call `c` reads as its callee: its one-segment path, when that is a name
/// elaboration generates. No function has such a name (E110). A call of a written name, such as
/// a parameter `f` in `f(x)`, reads no temporary, and the count of a written local's uses stays
/// the count of its uses as a value (`closure_let`).
pub(super) fn temporary(c: &y::Call) -> Option<&str> {
    match c.path.as_slice() {
        [n] if generated(n) => Some(n),
        _ => None,
    }
}

/// Counts the temporary `c` calls among its uses.
pub(super) fn count(c: &y::Call, uses: &mut HashMap<String, usize>) {
    temporary(c).into_iter().for_each(|n| count_name(n, uses));
}

impl Fold<'_> {
    /// The callee of `c` as it prints: the expression of the pending temporary it calls, folded
    /// back in, else its path.
    pub(super) fn callee(&mut self, c: &y::Call) -> Expr {
        if let Some(n) = temporary(c)
            && let Some(Pending::Expr(_)) = self.pending.get(n)
            && let Some(Pending::Expr(x)) = self.pending.remove(n)
        {
            return x;
        }
        path_expr(&c.path)
    }
}
