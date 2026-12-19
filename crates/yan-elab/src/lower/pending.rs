//! A lambda bound with no expected type is lowered at its first call or use, where its types
//! become known (`pending`). Its captures must still be the bindings its definition sees: a
//! comprehension target or a parameter of the same name at the first use would be captured in
//! their place (#3953). Each free name's binding is kept from the definition and compared there.

use super::*;

#[derive(Clone)]
pub(super) struct Pending {
    pub target: j::Expr,
    pub value: j::Expr,
    /// Each name the lambda reads from outside it, with its binding at the definition.
    bindings: Vec<(String, Option<u32>)>,
}

impl Lower<'_, '_, '_> {
    /// Defers `target = value`, a lambda, to its first call or use.
    pub(super) fn defer(&mut self, n: &str, target: &j::Expr, value: &j::Expr) {
        let mut bindings: Vec<(String, Option<u32>)> = Vec::new();
        if let j::ExprKind::Lambda(ps, body) = &value.kind {
            subexprs::free_names(ps, body, &mut |m, _| {
                if !bindings.iter().any(|(b, _)| b == m) {
                    bindings.push((m.to_owned(), self.locals.get(m).map(|l| l.id)));
                }
            });
        }
        let p = Pending {
            target: target.clone(),
            value: value.clone(),
            bindings,
        };
        self.pending.insert(n.to_owned(), p);
    }

    /// The deferred `(target, lambda)` of `n`, lowered now. A name the lambda reads that is bound
    /// otherwise here than at its definition would be captured wrongly, so that is E017.
    pub(super) fn take_pending(&mut self, n: &str) -> R<(j::Expr, j::Expr)> {
        let p = self.pending.remove(n).expect("checked");
        let moved = (p.bindings.iter())
            .find(|(m, id)| self.locals.get(m).map(|l| l.id) != *id)
            .map(|(m, _)| m.clone());
        if let Some(m) = moved {
            return unsupported(yan_diag::message(
                "E017.lambda_capture_rebound",
                &[("f", n), ("n", &m)],
            ));
        }
        Ok((p.target, p.value))
    }
}
