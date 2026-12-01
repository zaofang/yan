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
                positional: f
                    .params
                    .iter()
                    .filter(|p| !matches!(p, j::Param::Slash))
                    .take_while(|p| !matches!(p, j::Param::Pack { .. }))
                    .count(),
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
    params: Vec<String>,
}

impl<'a> Prove<'a> {
    pub(crate) fn of(cx: &'a crate::Cx<'_>, f: &j::FuncDef, body: &'a j::Body) -> Option<Self> {
        Some(Prove {
            code: cx.prove?,
            pres: &cx.pres,
            contracts: &body.contracts,
            params: names(&f.params),
        })
    }
}

impl Solver<'_> {
    /// The function's own `requires` hold in its body (R340), and `old_p` is `p` on entry.
    pub(super) fn entry(&mut self, f: &mut Facts) {
        let Some((contracts, params)) =
            self.prove.as_ref().map(|p| (p.contracts, p.params.clone()))
        else {
            return;
        };
        for c in contracts {
            match c {
                j::Contract::Pre(e) => self.assume(e, true, f),
                j::Contract::Decreases(e) => self.unproven(e.span, "`decreases`"),
                _ => {}
            }
        }
        for p in params {
            f.lin.extend(eq(
                &Lin::term(var(&format!("old_{p}"))),
                &Lin::term(var(&p)),
            ));
        }
    }

    /// Each `ensures` where the function returns `value`, bound to `out`.
    pub(super) fn returns(&mut self, at: Span, value: Option<&j::Expr>, f: &Facts) {
        let Some(contracts) = self.prove.as_ref().map(|p| p.contracts) else {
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
        let posts = contracts.iter().filter_map(|c| match c {
            j::Contract::Post(e) => Some(e),
            _ => None,
        });
        for (k, e) in posts.enumerate() {
            let mut neg = Facts::default();
            self.assume(e, false, &mut neg);
            self.decide(at, &f, neg, &format!("`ensures` {}", k + 1));
        }
    }

    /// Each `requires` of a module function at a call of it by name, with the arguments in
    /// place of the parameters.
    pub(super) fn calls(&mut self, at: Span, callee: &j::Expr, args: &[j::Arg], f: &Facts) {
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
    fn at_call(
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

    /// A written `invariant` is a goal on entry and at the end of the body, under the other
    /// invariants and the loop condition; a body with a `continue` has back edges the end
    /// facts do not cover, so its step is unproven. `decreases` is no goal a rule proves yet.
    pub(super) fn loop_clauses(
        &mut self,
        contracts: &[j::LoopContract],
        entry: &Facts,
        end: Option<&Facts>,
        continues: bool,
    ) {
        if self.prove.is_none() {
            return;
        }
        for c in contracts {
            match c {
                j::LoopContract::Invariant(e) => {
                    let mut neg = Facts::default();
                    self.assume(e, false, &mut neg);
                    self.decide(e.span, entry, neg.clone(), "`invariant` on entry");
                    match end {
                        Some(end) if !continues => {
                            self.decide(e.span, end, neg, "`invariant` after the body");
                        }
                        Some(_) => self.unproven(e.span, "`invariant` after the body"),
                        None => {}
                    }
                }
                j::LoopContract::Decreases(e) => self.unproven(e.span, "`decreases`"),
            }
        }
    }

    /// Proven when the facts with the negated goal `neg` have no integer solution (R605).
    /// `neg` may say less than the negation, never more, so a predicate outside the fragment
    /// is unproven.
    fn decide(&mut self, at: Span, f: &Facts, neg: Facts, clause: &str) {
        let mut all = f.clone();
        all.lin.extend(neg.lin);
        all.ors.extend(neg.ors);
        if !all
            .cases()
            .iter()
            .all(|c| unsat(&with_lens(c, &Lin::default())))
        {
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
