//! The `prove` level (8.5): contract clauses as goals for the solver of 8.6. A goal it does not
//! prove keeps its runtime check and is W420, or E603 in a `@@prove` module.

use super::*;

/// What a call of a module function relies on and gives, by function name.
pub(crate) type Pres = HashMap<String, Spec>;

pub(crate) struct Spec {
    params: Vec<String>,
    /// How many of `params` take a positional argument: a pack takes any number, so none
    /// after it has a position.
    positional: usize,
    requires: Vec<j::Expr>,
    ensures: Vec<j::Expr>,
}

impl Spec {
    /// Of a function of the one parameter `param` that requires `pred`.
    pub(super) fn of(param: &str, pred: &j::Expr) -> Self {
        Spec {
            params: vec![param.to_owned()],
            positional: 1,
            requires: vec![pred.clone()],
            ensures: Vec::new(),
        }
    }
}

fn names(params: &[j::Param]) -> Vec<String> {
    params
        .iter()
        .filter_map(|p| match p {
            j::Param::Value { name, .. } | j::Param::Pack { name, .. } => Some(name.clone()),
            j::Param::Slash => None,
        })
        .collect()
}

/// An `unsafe fn` is left out: its `requires` has no runtime check to fall back to (R1014).
pub(crate) fn pres(m: &j::Module) -> Pres {
    m.items
        .iter()
        .filter_map(|it| {
            let j::ItemKind::Func(f) = &it.kind else {
                return None;
            };
            let clauses = |post: bool| {
                f.body
                    .iter()
                    .flat_map(|b| &b.contracts)
                    .filter_map(|c| match c {
                        j::Contract::Pre(e) if !post => Some(e.clone()),
                        j::Contract::Post(e) if post => Some(e.clone()),
                        _ => None,
                    })
                    .collect::<Vec<_>>()
            };
            let spec = Spec {
                params: names(&f.params),
                positional: positional(&f.params),
                requires: clauses(false),
                ensures: clauses(true),
            };
            (f.unsafe_at.is_none() && !(spec.requires.is_empty() && spec.ensures.is_empty()))
                .then(|| (f.name.clone(), spec))
        })
        .collect()
}

pub(crate) struct Prove<'a> {
    /// E603 or W420.
    code: &'static str,
    pres: &'a Pres,
    /// Of the function being checked.
    contracts: &'a [j::Contract],
    inherited: Option<&'a Inherited>,
    name: String,
    params: Vec<String>,
    positional: usize,
}

/// A loop `decreases`, its value at the head of the body held in the term `m`.
pub(super) struct Measure {
    expr: j::Expr,
    m: String,
    bounded: bool,
}

/// The negated goal `c`; a goal that overflows says nothing, so it is unproven unless the
/// facts themselves are contradictory.
fn one(c: Option<Lin>) -> Facts {
    Facts {
        lin: c.into_iter().collect(),
        ..Facts::default()
    }
}

fn positional(params: &[j::Param]) -> usize {
    params
        .iter()
        .filter(|p| !matches!(p, j::Param::Slash))
        .take_while(|p| !matches!(p, j::Param::Pack { .. }))
        .count()
}

impl<'a> Prove<'a> {
    pub(crate) fn of(cx: &'a crate::Cx<'_>, f: &j::FuncDef, body: &'a j::Body) -> Option<Self> {
        Some(Prove {
            code: cx.prove?,
            pres: &cx.pres,
            contracts: &body.contracts,
            inherited: cx.inherited.get(&f.name_span),
            name: f.name.clone(),
            params: names(&f.params),
            positional: positional(&f.params),
        })
    }
}

/// What a method has from its trait (8.5 rule 5).
pub(crate) struct Inherited {
    /// The clauses that are checked as its own.
    pub clauses: Vec<j::Contract>,
    /// The trait's `pre` where the method states its own: what the trait's `post` is owed under.
    pub given: Vec<j::Expr>,
}

impl Solver<'_> {
    /// The function's own `requires` hold in its body (R340), and `old_p` is `p` on entry.
    pub(super) fn entry(&mut self, f: &mut Facts) {
        let Some((contracts, inherited, params)) =
            (self.prove.as_ref()).map(|p| (p.contracts, p.inherited, p.params.clone()))
        else {
            return;
        };
        let inherited = inherited.iter().flat_map(|i| &i.clauses);
        for c in contracts.iter().chain(inherited) {
            if let j::Contract::Pre(e) = c {
                self.assume(e, true, f);
            }
        }
        for p in &params {
            f.lin
                .extend(eq(&Lin::term(var(&format!("old_{p}"))), &Lin::term(var(p))));
        }
        for c in contracts {
            if let j::Contract::Decreases(e) = c {
                self.bounded(e, f, "`decreases`");
            }
        }
    }

    /// `assert e` is a goal under the facts at the statement (R1303).
    pub(super) fn assertion(&mut self, e: &j::Expr, f: &Facts) {
        if self.prove.is_none() {
            return;
        }
        let mut neg = Facts::default();
        self.assume(e, false, &mut neg);
        self.decide(e.span, f, neg, "`assert`");
    }

    /// `e >= 0` under `f`; unproven otherwise.
    fn bounded(&mut self, e: &j::Expr, f: &Facts, clause: &str) {
        if !self.nonneg(e, f) {
            self.unproven(e.span, clause);
        }
    }

    fn nonneg(&mut self, e: &j::Expr, f: &Facts) -> bool {
        let mut side = Vec::new();
        let Some(l) = self.lin(e, &mut side) else {
            return false;
        };
        let mut g = f.clone();
        g.lin.extend(side);
        self.holds(&g, one(Lin::konst(-1).sub(&l)))
    }

    /// At a call of the function itself, each single-term `decreases` is smaller than on entry.
    fn recursion(&mut self, at: Span, args: &[j::Arg], f: &Facts) {
        let Some((contracts, params, positional)) = self
            .prove
            .as_ref()
            .map(|p| (p.contracts, p.params.clone(), p.positional))
        else {
            return;
        };
        for c in contracts {
            let j::Contract::Decreases(e) = c else {
                continue;
            };
            let mut side = Vec::new();
            let Some(l) = self.lin(e, &mut side) else {
                continue;
            };
            let mut before = Some(l.clone());
            let mut after = Some(l);
            for p in &params {
                before =
                    before.and_then(|b| b.subst(&var(p), &Lin::term(var(&format!("old_{p}")))));
                after = after.and_then(|a| a.subst(&var(p), &Lin::term(format!("p:{p}"))));
            }
            let mut g = f.clone();
            for (i, p) in params.iter().enumerate() {
                let arg = args
                    .iter()
                    .find(|a| a.name.as_deref() == Some(p.as_str()))
                    .or_else(|| args.get(i).filter(|a| a.name.is_none() && i < positional));
                let Some(j::ArgKind::Expr(x)) = arg.map(|a| &a.kind) else {
                    continue;
                };
                let mut side = Vec::new();
                if let Some(lx) = self.lin(x, &mut side) {
                    g.lin.extend(side);
                    after = after.and_then(|a| a.subst(&format!("p:{p}"), &lx));
                }
            }
            let neg = after.zip(before).and_then(|(a, b)| ge(&a, &b));
            if !self.holds(&g, one(neg)) {
                self.unproven(at, "`decreases`");
            }
        }
    }

    /// Each `ensures` where the function returns `value`, bound to `out`.
    pub(super) fn returns(&mut self, at: Span, value: Option<&j::Expr>, f: &Facts) {
        let Some((contracts, inherited, params)) =
            (self.prove.as_ref()).map(|p| (p.contracts, p.inherited, p.params.clone()))
        else {
            return;
        };
        let mut f = f.clone();
        f.kill("out");
        if let Some(v) = value {
            let mut side = Vec::new();
            if let Some(l) = self.lin(v, &mut side) {
                f.lin.extend(side);
                f.lin.extend(eq(&Lin::term(var("out")), &l));
            }
            if let K::Name(n) = &v.kind {
                f.lin.extend(eq(&Lin::term(len("out")), &Lin::term(len(n))));
            }
        }
        fn post(c: &j::Contract) -> Option<&j::Expr> {
            match c {
                j::Contract::Post(e) => Some(e),
                _ => None,
            }
        }
        for (k, e) in contracts.iter().filter_map(post).enumerate() {
            let mut neg = Facts::default();
            self.assume(e, false, &mut neg);
            self.decide(at, &f, neg, &format!("`ensures` {}", k + 1));
        }
        let Some(inherited) = inherited else {
            return;
        };
        let mut entry = Facts::default();
        for e in &inherited.given {
            self.assume(e, true, &mut entry);
        }
        for p in &params {
            entry.subst(&var(p), &Lin::term(var(&format!("old_{p}"))));
            entry
                .ors
                .retain(|d| !d.iter().flatten().any(|c| c.mentions(&len(p))));
            entry.lin.retain(|c| !c.mentions(&len(p)));
        }
        f.lin.extend(entry.lin);
        f.ors.extend(entry.ors);
        for (k, e) in inherited.clauses.iter().filter_map(post).enumerate() {
            let mut neg = Facts::default();
            self.assume(e, false, &mut neg);
            self.decide(at, &f, neg, &format!("`ensures` {} of its trait", k + 1));
        }
    }

    /// Each `requires` of a module function at a call of it by name, with the arguments in
    /// place of the parameters.
    pub(super) fn calls(&mut self, at: Span, callee: &j::Expr, args: &[j::Arg], f: &Facts) {
        if let (K::Name(n), Some(p)) = (&callee.kind, &self.prove)
            && *n == p.name
        {
            self.recursion(at, args, f);
        }
        let Some(spec) = self.spec(callee) else {
            return;
        };
        for (k, e) in spec.requires.iter().enumerate() {
            let mut neg = Facts::default();
            self.assume(e, false, &mut neg);
            let neg = self.at_call(neg, spec, args, None);
            let K::Name(name) = &callee.kind else {
                return;
            };
            self.decide(at, f, neg, &format!("`requires` {} of `{name}`", k + 1));
        }
    }

    /// After `target = g(args)`, the `ensures` of the module function `g` hold of `target`:
    /// they are proven or checked at this level (R340).
    pub(super) fn result(&mut self, target: &j::Expr, value: &j::Expr, f: &mut Facts) {
        let (K::Name(t), K::Call(callee, args)) = (&target.kind, &value.kind) else {
            return;
        };
        let Some(spec) = self.spec(callee) else {
            return;
        };
        for e in &spec.ensures {
            let mut pos = Facts::default();
            self.assume(e, true, &mut pos);
            let pos = self.at_call(pos, spec, args, Some(t));
            f.lin.extend(pos.lin);
            f.ors.extend(pos.ors);
        }
    }

    fn spec<'s>(&self, callee: &j::Expr) -> Option<&'s Spec>
    where
        Self: 's,
    {
        let K::Name(name) = &callee.kind else {
            return None;
        };
        let pres: &'s Pres = self.prove.as_ref().map(|p| p.pres)?;
        pres.get(name)
    }

    /// `facts`, written over the parameters of `spec` (and `out`), read at a call with `args`
    /// whose result is bound to `result`. A parameter whose argument is not linear, is passed
    /// `&` to a call already made, or mentions `result` stays a free variable, which can only
    /// make a goal harder to prove. Renaming goes through placeholders, so a parameter does
    /// not capture the caller's variable of its name.
    pub(super) fn at_call(
        &mut self,
        mut facts: Facts,
        spec: &Spec,
        args: &[j::Arg],
        result: Option<&str>,
    ) -> Facts {
        facts.subst(&var("out"), &Lin::term("r:".to_owned()));
        facts.subst(&len("out"), &Lin::term("rl:".to_owned()));
        for p in &spec.params {
            let held = Lin::term(format!("p:{p}"));
            facts.subst(&var(p), &held);
            facts.subst(&var(&format!("old_{p}")), &held);
            facts.subst(&len(p), &Lin::term(format!("pl:{p}")));
        }
        for (i, p) in spec.params.iter().enumerate() {
            let arg = args
                .iter()
                .find(|a| a.name.as_deref() == Some(p.as_str()))
                .or_else(|| {
                    args.get(i)
                        .filter(|a| a.name.is_none() && i < spec.positional)
                });
            let x = match arg.map(|a| &a.kind) {
                Some(j::ArgKind::Expr(x) | j::ArgKind::Become(x)) => x,
                Some(j::ArgKind::Ref(x)) if result.is_none() => x,
                _ => continue,
            };
            let stale =
                |c: &Lin| result.is_some_and(|t| c.mentions(&var(t)) || c.mentions(&len(t)));
            let mut side = Vec::new();
            if let Some(l) = self.lin(x, &mut side)
                && !stale(&l)
                && !side.iter().any(stale)
            {
                facts.lin.extend(side);
                facts.subst(&format!("p:{p}"), &l);
            }
            if let K::Name(a) = &x.kind
                && result != Some(a.as_str())
            {
                facts.subst(&format!("pl:{p}"), &Lin::term(len(a)));
            }
        }
        if let Some(t) = result {
            facts.subst("r:", &Lin::term(var(t)));
            facts.subst("rl:", &Lin::term(len(t)));
        }
        facts
    }

    /// Each loop `decreases` is bounded below at the head of the body; its value there is
    /// held in a term the body cannot change.
    pub(super) fn measures(
        &mut self,
        contracts: &[j::LoopContract],
        head: &mut Facts,
    ) -> Vec<Measure> {
        if self.prove.is_none() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for c in contracts {
            let j::LoopContract::Decreases(e) = c else {
                continue;
            };
            let bounded = self.nonneg(e, head);
            let mut side = Vec::new();
            let m = self.fresh();
            if let Some(l) = self.lin(e, &mut side) {
                head.lin.extend(side);
                head.lin.extend(eq(&Lin::term(m.clone()), &l));
            }
            out.push(Measure {
                expr: e.clone(),
                m,
                bounded,
            });
        }
        out
    }

    /// A written `invariant` is a goal on entry and at every edge back to the head: the end of
    /// the body and each `continue`, under the other invariants and the loop condition. A
    /// `decreases` is bounded below at the head and smaller at every such edge. A labelled
    /// `continue` that may reach the loop leaves the step unproven.
    pub(super) fn loop_clauses(
        &mut self,
        contracts: &[j::LoopContract],
        entry: &Facts,
        end: Option<&Facts>,
        edges: &Edges,
        measures: &[Measure],
    ) {
        if self.prove.is_none() {
            return;
        }
        let back: Vec<&Facts> = end.into_iter().chain(&edges.facts).collect();
        let reaches = !back.is_empty() || edges.unknown;
        for c in contracts {
            let j::LoopContract::Invariant(e) = c else {
                continue;
            };
            let mut neg = Facts::default();
            self.assume(e, false, &mut neg);
            self.decide(e.span, entry, neg.clone(), "`invariant` on entry");
            if reaches && (edges.unknown || !back.iter().all(|f| self.holds(f, neg.clone()))) {
                self.unproven(e.span, "`invariant` after the body");
            }
        }
        for m in measures {
            let mut ok = m.bounded && !edges.unknown;
            for f in &back {
                if !ok {
                    break;
                }
                let mut g = (*f).clone();
                let mut side = Vec::new();
                ok = match self.lin(&m.expr, &mut side) {
                    Some(l) => {
                        g.lin.extend(side);
                        self.holds(&g, one(ge(&l, &Lin::term(m.m.clone()))))
                    }
                    None => false,
                };
            }
            if !ok {
                self.unproven(m.expr.span, "`decreases`");
            }
        }
    }

    /// The facts with the negated goal `neg` have no integer solution (R605). `neg` may say
    /// less than the negation, never more, so a predicate outside the fragment is unproven.
    pub(super) fn holds(&self, f: &Facts, neg: Facts) -> bool {
        let mut all = f.clone();
        all.lin.extend(neg.lin);
        all.ors.extend(neg.ors);
        all.cases()
            .iter()
            .all(|c| unsat(&with_lens(c, &Lin::default())))
    }

    fn decide(&mut self, at: Span, f: &Facts, neg: Facts, clause: &str) {
        if !self.holds(f, neg) {
            self.unproven(at, clause);
        }
    }

    fn unproven(&mut self, at: Span, clause: &str) {
        let code = self.prove.as_ref().map_or("W420", |p| p.code);
        let key = match code {
            "E603" => "E603.not_proven",
            _ => "W420.fell_back",
        };
        self.out.push(Finding {
            code,
            span: at,
            message: yan_diag::message(key, &[("clause", clause)]),
        });
    }
}
