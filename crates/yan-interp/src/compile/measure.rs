//! Loop `invariant` and `decreases`, and a function's `decreases`, checked at run time
//! (RFC 0195 D1): the same predicates at the same points as the goals of R1300 to R1302.

use super::*;

/// A function's `decreases`: the registers its value on entry is in, and what a call of the
/// function by name must stay below.
pub(super) struct FnMeasure {
    /// The items a recursive call resolves to: the function's own, its generic and its other
    /// instances, each with its own parameters and measure, which an instance of optimized
    /// Yan Core has specialized.
    funcs: Vec<(usize, Params, Vec<Expr>)>,
    /// The registers and types in scope on entry: a call evaluates the measure in its
    /// declaration's scope, with only the parameters rebound, whatever the body has bound
    /// since.
    regs: Map<Name, Reg>,
    tys: Map<Name, Type>,
    entry: Vec<Reg>,
    clause: u32,
}

type Params = Vec<(Name, Option<Type>)>;

fn params(f: &FnDef) -> Params {
    f.params
        .iter()
        .map(|p| match p {
            Param::Value { name, ty, .. } => (name.clone(), Some(ty.clone())),
            Param::Cap { name, .. } => (name.clone(), None),
        })
        .collect()
}

fn decreases(f: &FnDef) -> Option<&Vec<Expr>> {
    f.contracts.iter().find_map(|k| match k {
        Contract::Decreases(es) => Some(es),
        _ => None,
    })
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
    pub(super) fn fn_measure(&mut self, func: usize, f: &FnDef) {
        let has = f
            .contracts
            .iter()
            .any(|k| matches!(k, Contract::Decreases(_)));
        if let Some(b) = &f.body {
            self.loops = yan_core::path::loop_clauses(b, self.clause + u32::from(has));
        }
        let Some(es) = decreases(f) else {
            return;
        };
        let clause = self.clause;
        self.clause += 1;
        // Specialization binds a `comptime` parameter's value, or function value, by a `let`
        // at the top of an instance's body, which has not run when the measure is taken.
        let ps = params(f);
        let bound = |n: &Name| {
            !ps.iter().any(|(p, _)| p == n)
                && f.body.as_ref().is_some_and(|b| {
                    b.stmts.iter().any(
                        |s| matches!(&s.kind, StmtKind::Let { pat: Pat::Bind(b), .. } if b == n),
                    )
                })
        };
        if self.code.declaring_item != self.code.name
            && es.iter().any(|e| {
                let head = match e {
                    Expr::Call(c) if c.path.len() == 1 => Some(c.path[0].clone()),
                    _ => None,
                };
                free_vars(e).iter().chain(head.iter()).any(bound)
            })
        {
            self.unsupported("a `decreases` measure over a `comptime` parameter in an instance");
            return;
        }
        let k = self.measure_clause(ClauseKind::Decreases, clause, es);
        let entry = self.eval_measure(es);
        self.check_measure(k, entry.clone(), Vec::new());
        let funcs = self
            .g
            .instances
            .get(self.code.name.as_str())
            .into_iter()
            .flatten()
            .filter(|(id, _)| *id != func)
            .filter_map(|&(id, g)| decreases(g).map(|es| (id, params(g), es.clone())))
            .chain([(func, ps, es.clone())])
            .collect();
        self.measure = Some(FnMeasure {
            funcs,
            regs: self.regs.clone(),
            tys: self.tys.clone(),
            entry,
            clause,
        });
    }

    /// At a call that resolves to the function itself, the measure of the arguments must be
    /// below its value on entry. The measure is taken while its own expressions compile, so a
    /// measure that calls the function is not checked again.
    pub(super) fn call_measure(&mut self, callee: usize, c: &Call) {
        let Some(m) = self.measure.take() else {
            return;
        };
        if let Some((_, params, exprs)) = m.funcs.iter().find(|(id, ..)| *id == callee) {
            // Every argument is read before any parameter is rebound: `f(b, a)` swaps them.
            let mut args = Vec::new();
            for ((p, ty), a) in params.iter().zip(&c.args) {
                let Arg::Value(_, a, _) = a else { continue };
                let src = match self.typed_atom(a, ty.as_ref()) {
                    Ok(o) => o,
                    Err(e) => {
                        self.unsupported(e);
                        self.measure = Some(m);
                        return;
                    }
                };
                let dst = self.temp();
                self.emit(Op::Move { dst, src });
                args.push((p.clone(), dst));
            }
            let regs = std::mem::replace(&mut self.regs, m.regs.clone());
            let tys = std::mem::replace(&mut self.tys, m.tys.clone());
            self.regs.extend(args);
            let k = self.measure_clause(ClauseKind::Decreases, m.clause, exprs);
            let now = self.eval_measure(exprs);
            self.regs = regs;
            self.tys = tys;
            self.check_measure(k, now, m.entry.clone());
        }
        self.measure = Some(m);
    }

    /// The checks at a loop head: each `invariant`, then the `decreases` measure, whose
    /// registers and clause it returns.
    pub(super) fn loop_head(
        &mut self,
        s: &Stmt,
        invariants: &[Expr],
        decreases: &[Expr],
    ) -> Option<(Vec<Reg>, u32)> {
        // A closure, whose loops no item numbered, counts on from its own clauses.
        let n = (invariants.len() + usize::from(!decreases.is_empty())) as u32;
        let first = match self.loops.get(&std::ptr::from_ref(s)) {
            Some(&c) => c,
            None => {
                self.clause += n;
                self.clause - n
            }
        };
        for (i, e) in invariants.iter().enumerate() {
            let clause = first + i as u32;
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
        let clause = first + invariants.len() as u32;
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
