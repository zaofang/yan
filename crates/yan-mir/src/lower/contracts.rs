//! Contract checks in a function body: `requires` on entry, `ensures` at every normal return (R882).

use super::*;

#[derive(Default)]
pub(super) struct Ensures {
    pub(super) clauses: Vec<(y::Expr, i128)>,
    olds: Vec<(String, Var)>,
}

impl Ensures {
    pub(super) fn is_empty(&self) -> bool {
        self.clauses.is_empty()
    }
}

impl Fn<'_, '_> {
    /// Panic with kind `contract` unless predicate `e`, clause `clause` of the item, holds.
    pub(super) fn check_clause(&mut self, e: &y::Expr, clause: i128) -> R<()> {
        let t = self.expr(e)?;
        let mut fields = vec![("clause".to_owned(), Operand::Int(clause))];
        if let Some(h) = self.item.clone() {
            fields.push(("item".to_owned(), self.lit(&h)));
        }
        for n in free_names(e) {
            if let Some(v) = self.scalar_field(&y::Atom::Name(n.clone(), Default::default())) {
                fields.push((n, v));
            }
        }
        let fields = fields.into_iter().map(|(n, v)| (self.lit(&n), v)).collect();
        self.check_fields(t, "contract", fields);
        Ok(())
    }

    /// Snapshot each parameter `p` that an `ensures` reads as `old_p`, the entry value.
    pub(super) fn bind_olds(&mut self) -> R<()> {
        let mut olds = Vec::new();
        for (e, _) in &self.ensures.clauses {
            for n in free_names(e) {
                if let Some(p) = n.strip_prefix("old_")
                    && !self.names.contains_key(&n)
                    && !olds.iter().any(|(name, _)| *name == n)
                    && let Some(v) = self.names.get(p)
                {
                    olds.push((n, v.clone()));
                }
            }
        }
        for (n, v) in olds {
            let var = self.var(v.shape.clone());
            let value = self.clone_value(Self::ops(&v), &v.shape)?;
            self.copy_to(&var.locals, value);
            self.ensures.olds.push((n, var));
        }
        Ok(())
    }

    pub(super) fn drop_olds(&mut self) {
        for (_, v) in self.ensures.olds.clone().into_iter().rev() {
            self.glue(&v.shape, &Self::ops(&v));
        }
    }

    pub(super) fn check_return_at(&mut self, b: &y::Block, i: usize) -> R<()> {
        if !self.ensures.is_empty()
            && let Some(a) = yan_check::return_check_at(b, i, &self.flags)
        {
            self.line = b.stmts[i].span.line;
            let ok = self.sig(self.me as FuncId).ok;
            let v = self.atom(a, &ok)?;
            self.check_ensures(&v, &ok)?;
        }
        Ok(())
    }

    /// Bind `out` to the returned value `v` at the return itself, as before the postconditions
    /// moved ahead of the return's cleanup (`check_return_at`), so that the MIR of a function
    /// without `ensures` is unchanged.
    pub(super) fn bind_out(&mut self, v: &[Operand], ok: &Shape) {
        let out = self.var(ok.clone());
        self.copy_to(&out.locals.clone(), v.to_vec());
    }

    /// Check every `ensures` with `out` bound to the returned value `v` of shape `ok`.
    fn check_ensures(&mut self, v: &[Operand], ok: &Shape) -> R<()> {
        let out = self.var(ok.clone());
        self.copy_to(&out.locals.clone(), v.to_vec());
        let mut bindings = self.ensures.olds.clone();
        bindings.push(("out".to_owned(), out));
        let shadowed: Vec<_> = bindings
            .into_iter()
            .map(|(n, v)| {
                let old = self.names.insert(n.clone(), v);
                (n, old)
            })
            .collect();
        for (e, clause) in self.ensures.clauses.clone() {
            self.check_clause(&e, clause)?;
        }
        for (n, old) in shadowed {
            if let Some(old) = old {
                self.names.insert(n, old);
            } else {
                self.names.remove(&n);
            }
        }
        Ok(())
    }
}
