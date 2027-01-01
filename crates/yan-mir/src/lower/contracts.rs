//! Contract checks in a function body: `requires` on entry, `ensures` at every normal return (R882).

use super::*;

#[derive(Default)]
pub(super) struct Ensures {
    pub(super) clauses: Vec<(y::Expr, i128)>,
    /// Each `old_p` snapshot, and whether it owns its slots (a copy dropped on every exit).
    olds: Vec<(String, Var, bool)>,
    /// The position the next loop or measure clause takes (RFC 0195 D2).
    pub(super) next: i128,
    /// The first clause position of each checked loop, by the address of its statement.
    pub(super) loops: std::collections::HashMap<*const y::Stmt, u32>,
    /// The function's `decreases`, checked at each call of it by name.
    pub(super) measure: Option<super::measure::FnMeasure>,
}

impl Ensures {
    pub(super) fn is_empty(&self) -> bool {
        self.clauses.is_empty()
    }
}

impl Fn<'_, '_> {
    /// Panic at contract site `site` unless predicate `e`, clause `clause` of the item, holds.
    pub(super) fn check_clause(&mut self, e: &y::Expr, clause: i128, site: &'static str) -> R<()> {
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
        self.check_fields(t, site, fields);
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
            if matches!(v.shape, Shape::Fn(..)) && self.is_let_param(&v) {
                // A `let` parameter keeps its entry value and outlives every postcondition, so
                // its snapshot reads the parameter's slots and owns nothing; any other closure
                // is snapshotted by a copy (`copy_closure`).
                self.ensures.olds.push((n, v, false));
                continue;
            }
            let var = self.var(v.shape.clone());
            let value = self.clone_value(Self::ops(&v), &v.shape)?;
            self.copy_to(&var.locals, value);
            self.ensures.olds.push((n, var, true));
        }
        Ok(())
    }

    /// Whether `v` holds exactly the slots of a `let` parameter of this function.
    fn is_let_param(&self, v: &Var) -> bool {
        let mut at: Local = 0;
        for (conv, shape) in self.sig(self.me as FuncId).params {
            let w = shape.tys().len() as Local;
            if w > 0 && v.locals.first() == Some(&at) {
                return conv == y::Conv::Let && v.locals.len() as Local == w;
            }
            at += w;
        }
        false
    }

    pub(super) fn drop_olds(&mut self) {
        for (_, v, owned) in self.ensures.olds.clone().into_iter().rev() {
            if owned {
                self.glue(&v.shape, &Self::ops(&v));
            }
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
        let mut bindings: Vec<_> = self
            .ensures
            .olds
            .iter()
            .map(|(n, v, _)| (n.clone(), v.clone()))
            .collect();
        bindings.push(("out".to_owned(), out));
        let shadowed: Vec<_> = bindings
            .into_iter()
            .map(|(n, v)| {
                let old = self.names.insert(n.clone(), v);
                (n, old)
            })
            .collect();
        for (e, clause) in self.ensures.clauses.clone() {
            self.check_clause(&e, clause, "contract.ensures")?;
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

#[cfg(test)]
mod tests {
    fn lower(conv: &str) -> Result<crate::Program, String> {
        let src = format!(
            "module t\nfn yes(let g: Fn() -> i64) -> bool {{\n ret true\n}}\n\
             fn check({conv} f: Fn() -> i64) -> i64 ensures yes(let old_f) {{\n let r: i64 = f()\n ret r\n}}\n\
             fn main() -> Unit {{\n let f: Fn() -> i64 = fn []() -> i64 {{\n ret 1\n }}\n\
             let n: i64 = check({conv} f)\n assert eq_i64(let n, let 1)\n ret ()\n}}\n"
        );
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        crate::lower(&m.unwrap())
    }

    #[test]
    fn a_let_closure_parameter_snapshot_reads_the_parameter() {
        lower("let").expect("the snapshot of a `let` closure parameter lowers");
    }

    /// Any other closure parameter is snapshotted by a copy of its environment (RFC 0173 D4).
    #[test]
    fn a_sink_closure_parameter_snapshot_is_a_copy() {
        let p = lower("sink").expect("the snapshot of a `sink` closure parameter lowers");
        let copies = p
            .funcs
            .iter()
            .flat_map(|f| &f.blocks)
            .flat_map(|b| &b.insts)
            .any(|i| {
                matches!(
                    i,
                    crate::Inst::Rt {
                        f: crate::RtFn::ClosureCopy,
                        ..
                    }
                )
            });
        assert!(copies, "the snapshot copies the closure's environment");
    }

    /// The contract sites a module raises at in `mode`, each with its clause position.
    fn sites(mode: yan_core::build_mode::BuildMode) -> Vec<(&'static str, i128)> {
        let src = "module t\nfn f(let n: i64) -> i64\n requires ge_i64(let n, let 0)\n\
             ensures gt_i64(let out, let 100)\n requires lt_i64(let n, let 5)\n decreases n\n{\n\
             var i: i64 = 0\n loop 'l invariant le_i64(let i, let 9) decreases sub_checked_i64(let 9, let i) {\n\
             let done: bool = ge_i64(let i, let n)\n if done {\n break 'l\n }\n\
             i = add_checked_i64(let i, let 1)\n }\n ret i\n}\n\
             fn main() -> Unit {\n let r: i64 = f(let 3)\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = m.unwrap();
        let (p, _) = crate::lower_in(&m, &m, mode, crate::Made::Program).expect("lowers");
        let mut out: Vec<_> = p
            .funcs
            .iter()
            .flat_map(|f| &f.blocks)
            .filter_map(|b| match &b.term {
                crate::Term::PanicFields { kind, fields, .. } if kind.starts_with("contract") => {
                    let clause = fields.iter().find_map(|(n, v)| match (n, v) {
                        (crate::Operand::Str(i), crate::Operand::Int(c))
                            if p.strings[*i as usize] == "clause" =>
                        {
                            Some(*c)
                        }
                        _ => None,
                    });
                    Some((*kind, clause.expect("a clause field")))
                }
                _ => None,
            })
            .collect();
        out.sort();
        out.dedup();
        out
    }

    /// `checked-all` checks every clause at its site; `unchecked-proven` keeps only the
    /// `requires`, at the positions they have in every mode (8.5, R882, R1457).
    #[test]
    fn release_keeps_requires_at_their_positions_and_drops_the_rest() {
        use yan_core::build_mode::BuildMode;
        assert_eq!(
            sites(BuildMode::CheckedAll),
            [
                ("contract", 0),
                ("contract", 2),
                ("contract.decreases", 3),
                ("contract.decreases", 5),
                ("contract.ensures", 1),
                ("contract.invariant", 4),
            ]
        );
        assert_eq!(
            sites(BuildMode::UncheckedProven),
            [("contract", 0), ("contract", 2)]
        );
    }
}
