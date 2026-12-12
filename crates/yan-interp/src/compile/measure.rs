//! Loop `invariant` and `decreases`, and a function's `decreases`, checked at run time
//! (RFC 0195 D1): the same predicates at the same points as the goals of R1300 to R1302.

use super::*;

/// A function's `decreases`: the registers its value on entry is in, and what a call of the
/// function by name must stay below.
pub(super) struct FnMeasure {
    path: Path,
    params: Vec<Name>,
    exprs: Vec<Expr>,
    entry: Vec<Reg>,
    clause: u32,
}

impl FnC<'_, '_> {
    fn measure_clause(&mut self, kind: ClauseKind, clause: u32, es: &[Expr]) -> ContractC {
        let vars = es
            .iter()
            .flat_map(free_vars)
            .filter_map(|n| self.regs.get(&n).map(|r| (n, *r)))
            .collect();
        ContractC {
            item: self.item,
            clause,
            kind,
            vars,
            now: Vec::new(),
            prev: Vec::new(),
        }
    }

    fn eval_measure(&mut self, es: &[Expr]) -> Vec<Reg> {
        es.iter()
            .map(|e| {
                let t = self.temp();
                self.expr(e, t);
                t
            })
            .collect()
    }

    fn check_measure(&mut self, mut k: ContractC, now: Vec<Reg>, prev: Vec<Reg>) {
        let back = !prev.is_empty();
        k.now = now;
        k.prev = prev;
        let info = self.code.contracts.len() as u32;
        self.code.contracts.push(k);
        self.emit(Op::Decreases { info, back });
    }

    /// Evaluate the function's `decreases` on entry and check each component is at least 0.
    pub(super) fn fn_measure(&mut self, f: &FnDef) {
        let Some(es) = f.contracts.iter().find_map(|k| match k {
            Contract::Decreases(es) => Some(es),
            _ => None,
        }) else {
            return;
        };
        let clause = self.clause;
        self.clause += 1;
        let k = self.measure_clause(ClauseKind::Decreases, clause, es);
        let entry = self.eval_measure(es);
        self.check_measure(k, entry.clone(), Vec::new());
        let params = f
            .params
            .iter()
            .map(|p| match p {
                Param::Value { name, .. } | Param::Cap { name, .. } => name.clone(),
            })
            .collect();
        self.measure = Some(FnMeasure {
            path: f.path.clone(),
            params,
            exprs: es.clone(),
            entry,
            clause,
        });
    }

    /// At a call of the function by name, the measure of the arguments must be below its
    /// value on entry.
    pub(super) fn call_measure(&mut self, c: &Call) {
        let Some(m) = self.measure.take() else {
            return;
        };
        if c.path == m.path {
            let mut saved = Vec::new();
            for (p, a) in m.params.iter().zip(&c.args) {
                let Arg::Value(_, a, _) = a else { continue };
                let src = match self.atom(a) {
                    Ok(o) => o,
                    Err(e) => {
                        self.unsupported(e);
                        self.measure = Some(m);
                        return;
                    }
                };
                let dst = self.temp();
                self.emit(Op::Move { dst, src });
                saved.push((p.clone(), self.regs.insert(p.clone(), dst)));
            }
            let k = self.measure_clause(ClauseKind::Decreases, m.clause, &m.exprs);
            let now = self.eval_measure(&m.exprs);
            for (p, r) in saved.into_iter().rev() {
                match r {
                    Some(r) => self.regs.insert(p, r),
                    None => self.regs.remove(&p),
                };
            }
            self.check_measure(k, now, m.entry.clone());
        }
        self.measure = Some(m);
    }

    /// The checks at a loop head: each `invariant`, then the `decreases` measure, whose
    /// registers and clause it returns.
    pub(super) fn loop_head(
        &mut self,
        invariants: &[Expr],
        decreases: &[Expr],
    ) -> Option<(Vec<Reg>, u32)> {
        for e in invariants {
            let clause = self.clause;
            self.clause += 1;
            let k = self.measure_clause(ClauseKind::Invariant, clause, std::slice::from_ref(e));
            let t = self.temp();
            self.expr(e, t);
            let info = self.code.contracts.len() as u32;
            self.code.contracts.push(k);
            self.emit(Op::Check { src: t, info });
        }
        if decreases.is_empty() {
            return None;
        }
        let clause = self.clause;
        self.clause += 1;
        let k = self.measure_clause(ClauseKind::Decreases, clause, decreases);
        let head = self.eval_measure(decreases);
        self.check_measure(k, head.clone(), Vec::new());
        Some((head, clause))
    }

    /// At the edge back to the loop head, the measure must be below its value at the head.
    pub(super) fn loop_latch(&mut self, decreases: &[Expr], (head, clause): (Vec<Reg>, u32)) {
        let k = self.measure_clause(ClauseKind::Decreases, clause, decreases);
        let now = self.eval_measure(decreases);
        self.check_measure(k, now, head);
    }
}
