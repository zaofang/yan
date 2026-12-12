//! Loop `invariant` and `decreases`, and a function's `decreases`, checked at run time
//! (RFC 0195 D1): the same predicates at the same points as the goals of R1300 to R1302.

use super::*;

/// A measure's evaluated components, each with its scalar type.
type Measure = Vec<(Operand, Ty)>;

/// A function's `decreases`: its value on entry, and what a call of the function by name must
/// stay below.
#[derive(Clone)]
pub(super) struct FnMeasure {
    params: Vec<String>,
    exprs: Vec<y::Expr>,
    entry: Measure,
    clause: i128,
}

/// The result type of a call's builtin, from its std declaration (`-> int`).
fn declared_ret(path: &str) -> Option<Ty> {
    let e = registry::entry(id(path)?);
    let ret = e.sig.split_once(") -> ")?.1;
    let ret = ret.split([':', ' ']).next()?;
    match ret {
        "int" => Some(I64),
        _ => scalar_ty(ret),
    }
}

impl Fn<'_, '_> {
    /// The integer type of measure component `e`, or `None` for a sum or list value: a
    /// structural measure (N05), which has no run-time check (RFC 0195 D3).
    fn measure_ty(&mut self, e: &y::Expr) -> R<Option<Ty>> {
        let shape = match e {
            y::Expr::Atom(a) => Some(self.atom_any(a)?.1),
            y::Expr::Call(c) => match self.callee(c)? {
                Some(f) => Some(self.sig(f).ret),
                None => {
                    let path = c.path.join(".");
                    let ty = match scalar(&path) {
                        Some((
                            ScalarOp::CheckedAs(t) | ScalarOp::WrapAs(t) | ScalarOp::SatAs(t),
                            _,
                        )) => Some(Ty::Int(t)),
                        Some((
                            ScalarOp::AddChecked
                            | ScalarOp::SubChecked
                            | ScalarOp::MulChecked
                            | ScalarOp::FloorDiv
                            | ScalarOp::Mod,
                            t,
                        )) => t,
                        Some(_) => None,
                        None => declared_ret(&path),
                    };
                    ty.map(Shape::Scalar)
                }
            },
        };
        match shape {
            Some(Shape::Scalar(t @ Ty::Int(_))) => Ok(Some(t)),
            Some(
                Shape::List(_)
                | Shape::Sum(..)
                | Shape::Rec(..)
                | Shape::Named(_)
                | Shape::Boxed(_),
            ) => Ok(None),
            Some(Shape::BigInt) => unsupported("a `bigint` `decreases` measure in native code"),
            _ => unsupported("a `decreases` measure that is not an integer, a sum or a list"),
        }
    }

    /// Evaluate a measure into fresh locals, as its value at this point; `None` for a
    /// structural measure.
    fn eval_measure(&mut self, es: &[y::Expr]) -> R<Option<Measure>> {
        let mut tys = Vec::new();
        for e in es {
            match self.measure_ty(e)? {
                Some(t) => tys.push(t),
                None => return Ok(None),
            }
        }
        es.iter()
            .zip(tys)
            .map(|(e, ty)| {
                let v = self.expr_of(e, ty)?;
                let t = self.local(ty);
                self.emit(Inst::Copy { dst: t, src: v });
                Ok((Operand::Local(t), ty))
            })
            .collect::<R<_>>()
            .map(Some)
    }

    fn measure_fields(&mut self, es: &[y::Expr], clause: i128) -> Vec<(Operand, Operand)> {
        let mut fields = vec![("clause".to_owned(), Operand::Int(clause))];
        if let Some(h) = self.item.clone() {
            fields.push(("item".to_owned(), self.lit(&h)));
        }
        let mut seen = Vec::new();
        for n in es.iter().flat_map(free_names) {
            if seen.contains(&n) {
                continue;
            }
            if let Some(v) = self.scalar_field(&y::Atom::Name(n.clone(), Default::default())) {
                fields.push((n.clone(), v));
            }
            seen.push(n);
        }
        fields.into_iter().map(|(n, v)| (self.lit(&n), v)).collect()
    }

    fn cmp(&mut self, op: ScalarOp, ty: Ty, a: Operand, b: Operand) -> Operand {
        let t = self.local(Ty::Bool);
        self.emit(Inst::Scalar {
            dst: Some(t),
            op,
            ty,
            args: vec![a, b],
        });
        Operand::Local(t)
    }

    /// Panic with kind `contract` unless every signed component of `now` is at least 0.
    fn check_nonneg(&mut self, now: &[(Operand, Ty)], fields: Vec<(Operand, Operand)>) {
        let mut ok = Operand::Bool(true);
        for (v, ty) in now {
            if matches!(ty, Ty::Int(IntTy { signed: true, .. })) {
                let ge = self.cmp(ScalarOp::Ge, *ty, v.clone(), Operand::Int(0));
                ok = self.cmp(ScalarOp::And, Ty::Bool, ok, ge);
            }
        }
        self.check_fields(ok, "contract", fields);
    }

    /// Panic with kind `contract` unless `now` is lexicographically smaller than `prev`.
    fn check_below(
        &mut self,
        now: &[(Operand, Ty)],
        prev: &[(Operand, Ty)],
        fields: Vec<(Operand, Operand)>,
    ) {
        let mut ok = Operand::Bool(false);
        for ((a, ty), (b, _)) in now.iter().zip(prev).rev() {
            let lt = self.cmp(ScalarOp::Lt, *ty, a.clone(), b.clone());
            let eq = self.cmp(ScalarOp::Eq, *ty, a.clone(), b.clone());
            let rest = self.cmp(ScalarOp::And, Ty::Bool, eq, ok);
            ok = self.cmp(ScalarOp::Or, Ty::Bool, lt, rest);
        }
        self.check_fields(ok, "contract", fields);
    }

    /// Evaluate the function's `decreases` on entry, after its other clauses, and check each
    /// component is at least 0.
    pub(super) fn fn_measure(
        &mut self,
        contracts: &[y::Contract],
        params: &[y::Param],
        clause: i128,
    ) -> R<()> {
        self.ensures.next = clause;
        let Some(es) = contracts.iter().find_map(|k| match k {
            y::Contract::Decreases(es) => Some(es),
            _ => None,
        }) else {
            return Ok(());
        };
        let clause = self.next_clause();
        let fields = self.measure_fields(es, clause);
        let Some(entry) = self.eval_measure(es)? else {
            return Ok(());
        };
        self.check_nonneg(&entry, fields);
        let params = params
            .iter()
            .map(|p| match p {
                y::Param::Value { name, .. } | y::Param::Cap { name, .. } => name.clone(),
            })
            .collect();
        self.ensures.measure = Some(FnMeasure {
            params,
            exprs: es.clone(),
            entry,
            clause,
        });
        Ok(())
    }

    fn next_clause(&mut self) -> i128 {
        let c = self.ensures.next;
        self.ensures.next += 1;
        c
    }

    /// At a call of this function by name, the measure of the arguments must be below its
    /// value on entry.
    pub(super) fn call_measure(&mut self, func: FuncId, c: &y::Call) -> R<()> {
        if func != self.me as FuncId {
            return Ok(());
        }
        let Some(m) = self.ensures.measure.clone() else {
            return Ok(());
        };
        let mut saved = Vec::new();
        for (p, a) in m.params.iter().zip(&c.args) {
            let y::Arg::Value(_, a, _) = a else { continue };
            let (v, shape) = self.atom_any(a)?;
            let var = self.var(shape);
            self.copy_to(&var.locals.clone(), v);
            saved.push((p.clone(), self.names.insert(p.clone(), var)));
        }
        let fields = self.measure_fields(&m.exprs, m.clause);
        let now = self.eval_measure(&m.exprs);
        for (p, old) in saved.into_iter().rev() {
            match old {
                Some(v) => self.names.insert(p, v),
                None => self.names.remove(&p),
            };
        }
        if let Some(now) = now? {
            self.check_below(&now, &m.entry, fields);
        }
        Ok(())
    }

    /// The checks at a loop head: each `invariant`, then the `decreases` measure, whose value
    /// and clause it returns.
    pub(super) fn loop_head(
        &mut self,
        invariants: &[y::Expr],
        decreases: &[y::Expr],
    ) -> R<Option<(Measure, i128)>> {
        for e in invariants {
            let clause = self.next_clause();
            self.check_clause(e, clause)?;
        }
        if decreases.is_empty() {
            return Ok(None);
        }
        let clause = self.next_clause();
        let fields = self.measure_fields(decreases, clause);
        let Some(head) = self.eval_measure(decreases)? else {
            return Ok(None);
        };
        self.check_nonneg(&head, fields);
        Ok(Some((head, clause)))
    }

    /// At the edge back to the loop head, the measure must be below its value at the head.
    pub(super) fn loop_latch(
        &mut self,
        decreases: &[y::Expr],
        (head, clause): (Measure, i128),
    ) -> R<()> {
        let fields = self.measure_fields(decreases, clause);
        if let Some(now) = self.eval_measure(decreases)? {
            self.check_below(&now, &head, fields);
        }
        Ok(())
    }
}
