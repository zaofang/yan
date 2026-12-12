//! Loop `invariant` and `decreases`, and a function's `decreases`, checked at run time
//! (RFC 0195 D1): the same predicates at the same points as the goals of R1300 to R1302.

use super::*;

/// A measure's evaluated components, each with its scalar type. An `i128` or `u128` component
/// is two words, `hi` then `lo`, compared in that order.
type Measure = Vec<(Operand, Ty)>;

/// A function's `decreases`: its value on entry, and what a call of the function by name must
/// stay below.
#[derive(Clone)]
pub(super) struct FnMeasure {
    /// The names in scope on entry: a call evaluates the measure in its declaration's scope,
    /// with only the parameters rebound, whatever the body has bound since.
    names: HashMap<String, Var>,
    exprs: Vec<y::Expr>,
    entry: Measure,
    clause: i128,
}

/// A builtin's declared result.
enum Declared<'c> {
    /// A named type: its shape, `None` for one that is neither a scalar nor a `bigint`.
    Named(Option<Shape>),
    /// A type parameter, as the call's type argument gives it.
    Param(&'c y::Type),
}

/// The result of builtin call `c`, from its registry signature: a std declaration's
/// `) -> int: ...` or a scalar op's `1 args -> i64`. `None` for a builtin the registry lacks,
/// a type parameter the call does not give, or a named type this cannot shape.
fn declared_ret<'c>(path: &str, c: &'c y::Call) -> Option<Declared<'c>> {
    let sig = registry::entry(id(path)?).sig;
    let (head, ret) = sig
        .split_once(") -> ")
        .or_else(|| sig.split_once(" args -> "))?;
    let ret = ret.split_once(':').map_or(ret, |(r, _)| r).trim();
    let tparams: Vec<&str> = match head.split_once('(').map(|(h, _)| h) {
        Some(h) => h.split_once('[').map_or(Vec::new(), |(_, ps)| {
            (ps.trim_end_matches(']').split(','))
                .map(|p| p.split(':').next().unwrap_or("").trim())
                .collect()
        }),
        None => Vec::new(),
    };
    let name = |t: &str| t.split('[').next().unwrap_or(t).trim().to_owned();
    Some(Declared::Named(
        match tparams.iter().position(|p| *p == name(ret)) {
            Some(i) if ret == tparams[i] => match c.targs.get(i)? {
                y::TArg::Type(t) => return Some(Declared::Param(t)),
                y::TArg::Nat(_) => return None,
            },
            // `list[T]` and the like are not integers whatever `T` is.
            Some(_) => None,
            None => match ret {
                "int" => Some(Shape::Scalar(I64)),
                "bigint" => Some(Shape::BigInt),
                "i128" | "u128" => return None,
                r => scalar_ty(r).map(Shape::Scalar),
            },
        },
    ))
}

/// A measure component's integer shape, `Err` with why native code cannot check it (a
/// `bigint`, #3603, or a type it cannot tell), or `None` for a component that is not an
/// integer.
fn integer(s: Option<Shape>) -> Option<Result<Shape, &'static str>> {
    match s {
        Some(s @ Shape::Scalar(Ty::Int(_))) => Some(Ok(s)),
        Some(Shape::Rec(n, f)) if matches!(n.as_str(), "i128" | "u128") => {
            Some(Ok(Shape::Rec(n, f)))
        }
        Some(Shape::BigInt) => Some(Err("a `bigint` `decreases` measure")),
        Some(_) => None,
        None => Some(Err("a `decreases` measure of unknown type")),
    }
}

/// A function's parameters, `None` for a capability's type.
fn measure_params(f: &y::FnDef) -> Vec<(String, Option<y::Type>)> {
    (f.params.iter())
        .map(|p| match p {
            y::Param::Value { name, ty, .. } => (name.clone(), Some(ty.clone())),
            y::Param::Cap { name, .. } => (name.clone(), None),
        })
        .collect()
}

impl<'m> Fn<'_, 'm> {
    /// The integer shape of measure component `e`, `Err` with the reason for an integer
    /// native code cannot check, or `None` for any other value: a sum or list is a structural
    /// measure (N05), and no non-integer measure has a run-time check (RFC 0195 D3).
    fn measure_shape(&mut self, e: &y::Expr) -> R<Option<Result<Shape, &'static str>>> {
        let class = self.measure_class(e)?;
        // A checked measure reads its operands: one it moves or writes is dropped or changed
        // twice. An unchecked one is never evaluated.
        if let (Some(Ok(_)), y::Expr::Call(c)) = (&class, e)
            && c.args
                .iter()
                .any(|a| matches!(a, y::Arg::Value(conv, ..) if *conv != y::Conv::Let))
        {
            return Ok(Some(Err(
                "a `decreases` measure that passes an argument by `sink` or `inout`",
            )));
        }
        Ok(class)
    }

    fn measure_class(&mut self, e: &y::Expr) -> R<Option<Result<Shape, &'static str>>> {
        let shape = match e {
            y::Expr::Atom(a) => Some(self.atom_any(a)?.1),
            y::Expr::Call(c) => match self.callee(c)? {
                Some(f) => Some(self.sig(f).ret),
                // A local function value answers to its name before a builtin, as in `call`.
                None if let [_] = c.path.as_slice()
                    && let Some(Var {
                        shape: Shape::Fn(_, ret),
                        ..
                    }) = self.names.get(&c.path.join(".")) =>
                {
                    Some((**ret).clone())
                }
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
                            | ScalarOp::Mod
                            | ScalarOp::And
                            | ScalarOp::Or
                            | ScalarOp::Xor
                            | ScalarOp::Not
                            | ScalarOp::Neg
                            | ScalarOp::Add
                            | ScalarOp::Sub
                            | ScalarOp::Mul
                            | ScalarOp::Shl
                            | ScalarOp::Shr
                            | ScalarOp::WrappingShl
                            | ScalarOp::RotateLeft
                            | ScalarOp::RotateRight
                            | ScalarOp::SwapBytes
                            | ScalarOp::ReverseBits,
                            t,
                        )) => t,
                        Some((ScalarOp::Div, _)) => Some(Ty::F64),
                        Some((
                            ScalarOp::Eq
                            | ScalarOp::Ne
                            | ScalarOp::Lt
                            | ScalarOp::Le
                            | ScalarOp::Gt
                            | ScalarOp::Ge,
                            _,
                        )) => Some(Ty::Bool),
                        _ => match declared_ret(&path, c) {
                            Some(Declared::Named(None)) => return Ok(None),
                            Some(Declared::Named(s)) => return Ok(integer(s)),
                            Some(Declared::Param(t)) => return Ok(integer(Some(self.shape(t)?))),
                            None => None,
                        },
                    };
                    ty.map(Shape::Scalar)
                }
            },
        };
        Ok(integer(shape))
    }

    /// The value of measure component `e` of integer shape `shape`, as its words.
    fn measure_words(&mut self, e: &y::Expr, shape: Shape) -> R<Vec<(Operand, Ty)>> {
        let tys = match &shape {
            // `hi` compares as unsigned for a `u128`: the words are the two's-complement halves.
            Shape::Rec(n, _) if n == "u128" => vec![time::U64, time::U64],
            s => s.tys(),
        };
        let v = match e {
            y::Expr::Atom(a) => self.atom(a, &shape)?,
            y::Expr::Call(c) => {
                let var = self.var(shape);
                self.call(c, Some(var.clone()))?;
                Self::ops(&var)
            }
        };
        Ok(v.into_iter()
            .zip(tys)
            .map(|(v, ty)| {
                let t = self.local(ty);
                self.emit(Inst::Copy { dst: t, src: v });
                (Operand::Local(t), ty)
            })
            .collect())
    }

    /// Evaluate a measure into fresh locals, as its value at this point; `None` for a
    /// structural measure.
    fn eval_measure(&mut self, es: &[y::Expr]) -> R<Option<Measure>> {
        // Any non-integer component leaves the whole measure unchecked, wherever it stands;
        // only then does a component native code cannot check refuse the program.
        let mut shapes = Vec::new();
        for e in es {
            match self.measure_shape(e)? {
                Some(s) => shapes.push(s),
                None => return Ok(None),
            }
        }
        let shapes = match shapes.into_iter().collect::<Result<Vec<_>, _>>() {
            Ok(s) => s,
            Err(why) => return unsupported(why),
        };
        let mut out = Vec::new();
        for (e, s) in es.iter().zip(shapes) {
            out.extend(self.measure_words(e, s)?);
        }
        Ok(Some(out))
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

    /// Whether `c` may call an impl's method chosen by its receiver's type: no function of the
    /// module answers to its path, and some impl has a method its path may dispatch to.
    fn dispatches(&self, c: &y::Call) -> bool {
        let mono = self.mono.borrow();
        let Some(m) = mono.traits.dispatched(&c.path) else {
            return false;
        };
        let suffix = yan_core::trait_call::method_suffix(mono.traits.qualifier(&c.path), m);
        !mono.by_name.contains_key(&super::key(&c.path, &c.targs))
            && mono.by_name.keys().any(|k| k.ends_with(&suffix))
    }

    /// Evaluate the function's `decreases` on entry, after its other clauses, and check each
    /// component is at least 0. Number the loops of `body` after it, in source order.
    pub(super) fn fn_measure(
        &mut self,
        contracts: &[y::Contract],
        body: &'m y::Block,
        clause: i128,
    ) -> R<()> {
        let has = contracts
            .iter()
            .any(|k| matches!(k, y::Contract::Decreases(_)));
        self.ensures.loops = yan_core::path::loop_clauses(body, (clause + i128::from(has)) as u32);
        self.ensures.next = clause;
        let Some(es) = contracts.iter().find_map(|k| match k {
            y::Contract::Decreases(es) => Some(es),
            _ => None,
        }) else {
            return Ok(());
        };
        let clause = self.next_clause();
        let fields = self.measure_fields(es, clause);
        // Monomorphization drops a `comptime` parameter of an instance and binds its value with a
        // `let` in the body, where a recursive call's measure, taken from another instance's
        // arguments, cannot see it (#3607). In an instance, a name the measure reads that is not
        // a parameter and that the body binds is such a value, or a constant the body shadows.
        let (inst, params) = {
            let mono = self.mono.borrow();
            match mono.todo.get(self.me) {
                Some(Todo::Def(d)) => {
                    let f = mono.defs[*d];
                    let plain = mono.by_name.get(&super::key(&f.path, &[])) == Some(d);
                    (mono.sources[*d].is_some() && !plain, measure_params(f))
                }
                _ => (false, Vec::new()),
            }
        };
        let bound = |e: &y::Expr| {
            // A call's head is a name too: a `comptime` function value is bound in the body.
            let head = match e {
                y::Expr::Call(c) if c.path.len() == 1 => Some(c.path[0].clone()),
                _ => None,
            };
            inst && free_names(e).iter().chain(head.iter()).any(|n| {
                !params.iter().any(|(p, _)| p == n)
                    && body.stmts.iter().any(|s| {
                        matches!(&s.kind, y::StmtKind::Let { pat: y::Pat::Bind(b), .. } if b == n)
                    })
            })
        };
        // A non-integer component leaves the whole measure unchecked (D3), whatever else it
        // reads. Only a name, or a call that may dispatch to an impl on its receiver's type,
        // takes its type from the scope here, which cannot classify such a value.
        let scoped: Vec<bool> = es
            .iter()
            .map(|e| {
                bound(e)
                    && match e {
                        y::Expr::Atom(_) => true,
                        y::Expr::Call(c) => {
                            self.dispatches(c)
                                || bound(&y::Expr::Call(y::Call {
                                    args: Vec::new(),
                                    ..c.clone()
                                }))
                        }
                    }
            })
            .collect();
        for (e, scoped) in es.iter().zip(scoped) {
            if !scoped && matches!(self.measure_shape(e), Ok(None)) {
                return Ok(());
            }
        }
        if es.iter().any(bound) {
            return unsupported("a `decreases` measure over a `comptime` parameter");
        }
        let Some(entry) = self.eval_measure(es)? else {
            return Ok(());
        };
        self.check_nonneg(&entry, fields);
        self.ensures.measure = Some(FnMeasure {
            names: self.names.clone(),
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

    /// The first clause position of loop `s`; a closure, whose loops no item numbered, counts
    /// on from its own clauses.
    fn loop_clause(&mut self, s: &y::Stmt, n: usize) -> i128 {
        match self.ensures.loops.get(&std::ptr::from_ref(s)) {
            Some(&c) => i128::from(c),
            None => {
                let c = self.ensures.next;
                self.ensures.next += n as i128;
                c
            }
        }
    }

    /// At a call of this function, the measure of the arguments must be below its value on
    /// entry.
    pub(super) fn call_measure(&mut self, func: FuncId, c: &y::Call) -> R<()> {
        // Instances of one function run one body, so a call to any of them is recursive.
        let params = {
            let mono = self.mono.borrow();
            let def = |id: FuncId| match mono.todo.get(id as usize) {
                Some(Todo::Def(d)) => Some(*d),
                _ => None,
            };
            let (Some(me), Some(callee)) = (def(self.me as FuncId), def(func)) else {
                return Ok(());
            };
            let same = me == callee
                || matches!((&mono.sources[me], &mono.sources[callee]), (Some(a), Some(b)) if a == b);
            if !same {
                return Ok(());
            }
            // Another instance's measure is its own specialization of the source's: a helper
            // its type arguments select can differ from this instance's (`size[T](let x)`).
            let exprs = (me != callee).then(|| {
                mono.defs[callee].contracts.iter().find_map(|k| match k {
                    y::Contract::Decreases(es) => Some(es.clone()),
                    _ => None,
                })
            });
            (measure_params(mono.defs[callee]), exprs)
        };
        let (params, exprs) = params;
        // The measure is taken while its own expressions lower, so a measure that calls the
        // function is not checked again.
        let Some(m) = self.ensures.measure.take() else {
            return Ok(());
        };
        let r = match exprs {
            Some(Some(es)) => self.check_call_measure(
                &FnMeasure {
                    exprs: es,
                    ..m.clone()
                },
                &params,
                c,
            ),
            _ => self.check_call_measure(&m, &params, c),
        };
        self.ensures.measure = Some(m);
        r
    }

    /// `params` are the callee's, whose types an instance other than this one substitutes.
    fn check_call_measure(
        &mut self,
        m: &FnMeasure,
        params: &[(String, Option<y::Type>)],
        c: &y::Call,
    ) -> R<()> {
        // Every argument is read before any parameter is rebound: `f(b, a)` swaps them.
        let mut args = Vec::new();
        for ((p, ty), a) in params.iter().zip(&c.args) {
            let y::Arg::Value(_, a, _) = a else { continue };
            let (v, shape) = match ty {
                Some(ty) => {
                    let shape = self.shape(ty)?;
                    (self.atom(a, &shape)?, shape)
                }
                None => self.atom_any(a)?,
            };
            let var = self.var(shape);
            self.copy_to(&var.locals.clone(), v);
            args.push((p.clone(), var));
        }
        let caller = std::mem::replace(&mut self.names, m.names.clone());
        self.names.extend(args);
        let fields = self.measure_fields(&m.exprs, m.clause);
        let now = self.eval_measure(&m.exprs);
        self.names = caller;
        if let Some(now) = now? {
            // Another instance's measure can have other integer types: `g[i64]` calling
            // `g[u128]` (#3607).
            if !now
                .iter()
                .map(|(_, t)| t)
                .eq(m.entry.iter().map(|(_, t)| t))
            {
                return unsupported(
                    "a `decreases` measure whose recursive call is to an instance of another integer type",
                );
            }
            self.check_below(&now, &m.entry, fields);
        }
        Ok(())
    }

    /// The checks at a loop head: each `invariant`, then the `decreases` measure, whose value
    /// and clause it returns.
    pub(super) fn loop_head(
        &mut self,
        s: &y::Stmt,
        invariants: &[y::Expr],
        decreases: &[y::Expr],
    ) -> R<Option<(Measure, i128)>> {
        let n = invariants.len() + usize::from(!decreases.is_empty());
        let first = self.loop_clause(s, n);
        for (k, e) in invariants.iter().enumerate() {
            self.check_clause(e, first + k as i128)?;
        }
        if decreases.is_empty() {
            return Ok(None);
        }
        let clause = first + invariants.len() as i128;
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

#[cfg(test)]
mod tests {
    use super::*;

    fn call(path: &str, targ: Option<&str>) -> y::Call {
        let named = |n: &str| {
            y::TArg::Type(y::Type::Named(y::Named {
                path: vec![n.into()],
                args: vec![],
            }))
        };
        y::Call {
            path: path.split('.').map(Into::into).collect(),
            span: Default::default(),
            targs: targ.into_iter().map(named).collect(),
            args: vec![],
        }
    }

    /// A generic builtin's `T` result is its type argument, whatever integer type that is.
    #[test]
    fn a_type_parameter_result_is_the_type_argument() {
        for t in ["i64", "i128", "u128", "bigint"] {
            let c = call("std.prelude.abs", Some(t));
            let Some(Declared::Param(y::Type::Named(n))) = declared_ret("std.prelude.abs", &c)
            else {
                panic!("abs[{t}] is not its type argument");
            };
            assert_eq!(n.path, [t]);
        }
        assert!(declared_ret("std.prelude.abs", &call("std.prelude.abs", None)).is_none());
    }

    #[test]
    fn integer_shapes_are_checked_and_bigint_refused() {
        let rec = |n: &str| Some(Shape::Rec(n.into(), vec![]));
        assert!(matches!(integer(Some(Shape::Scalar(I64))), Some(Ok(_))));
        assert!(matches!(integer(rec("i128")), Some(Ok(_))));
        assert!(matches!(integer(rec("u128")), Some(Ok(_))));
        assert!(matches!(integer(Some(Shape::BigInt)), Some(Err(_))));
        assert!(matches!(integer(None), Some(Err(_))));
        assert!(integer(Some(Shape::Scalar(Ty::Bool))).is_none());
        assert!(integer(rec("Point")).is_none());
    }
}
