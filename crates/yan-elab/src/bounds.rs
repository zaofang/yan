//! The 8.6 bounds solver: linear facts over integer locals and list lengths, decided by
//! Fourier-Motzkin elimination with integer tightening. An index it proves needs no check, one it
//! refutes is E501, and one it cannot decide keeps its check and gets W820.

use std::collections::{BTreeMap, HashMap, HashSet};

use yan_diag::Span;
use yan_hir as j;
use yan_hir::ExprKind as K;

/// What an index expression indexes, as elaboration found it.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Site {
    List,
    Dict,
    /// An `Array` with these literal sizes, indexed one axis per part (11.2).
    Array(Vec<i64>),
    /// A call of the constructor of a newtype with this `where` clause (14.1).
    Where(std::rc::Rc<j::Expr>),
    /// One whose clause the solver cannot read.
    Unread,
}

pub(crate) struct Finding {
    pub code: &'static str,
    pub span: Span,
    pub message: String,
}

/// `sum(coef * term) + k >= 0`, or as a value, `sum(coef * term) + k`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) struct Lin {
    pub(crate) terms: BTreeMap<String, i128>,
    pub(crate) k: i128,
}

impl Lin {
    pub(crate) fn konst(k: i128) -> Lin {
        Lin {
            terms: BTreeMap::new(),
            k,
        }
    }

    pub(crate) fn term(t: String) -> Lin {
        Lin {
            terms: BTreeMap::from([(t, 1)]),
            k: 0,
        }
    }

    /// `c * self`, or `None` when a coefficient or the constant overflows `i128`: the solver
    /// never reasons with a wrapped constant (#2921).
    pub(crate) fn scale(&self, c: i128) -> Option<Lin> {
        let mut terms = BTreeMap::new();
        if c != 0 {
            for (t, a) in &self.terms {
                terms.insert(t.clone(), a.checked_mul(c)?);
            }
        }
        Some(Lin {
            terms,
            k: self.k.checked_mul(c)?,
        })
    }

    /// `self + o`, or `None` on overflow.
    pub(crate) fn add(&self, o: &Lin) -> Option<Lin> {
        self.combine(o, i128::checked_add)
    }

    /// `self - o`, or `None` on overflow. Computed directly, not as `self + (-1) * o`, so it
    /// is exact whenever the result fits.
    pub(crate) fn sub(&self, o: &Lin) -> Option<Lin> {
        self.combine(o, i128::checked_sub)
    }

    fn combine(&self, o: &Lin, op: fn(i128, i128) -> Option<i128>) -> Option<Lin> {
        let mut r = self.clone();
        for (t, a) in &o.terms {
            let e = r.terms.entry(t.clone()).or_insert(0);
            *e = op(*e, *a)?;
            if *e == 0 {
                r.terms.remove(t);
            }
        }
        r.k = op(r.k, o.k)?;
        Some(r)
    }

    fn mentions(&self, t: &str) -> bool {
        self.terms.contains_key(t)
    }

    /// Replaces `t` with `by`, or `None` on overflow.
    fn subst(&self, t: &str, by: &Lin) -> Option<Lin> {
        match self.terms.get(t) {
            None => Some(self.clone()),
            Some(&a) => {
                let mut r = self.clone();
                r.terms.remove(t);
                r.add(&by.scale(a)?)
            }
        }
    }

    /// Divides by the gcd of the coefficients, rounding the constant down: sound over integers.
    /// A gcd of `2**127` (every coefficient `i128::MIN`) does not fit and is left untightened,
    /// which is weaker but still sound.
    fn tighten(mut self) -> Lin {
        let g = self.terms.values().fold(0, |g, a| gcd(g, a.unsigned_abs()));
        if let Ok(g) = i128::try_from(g)
            && g > 1
        {
            for a in self.terms.values_mut() {
                *a /= g;
            }
            self.k = self.k.div_euclid(g);
        }
        self
    }
}

fn gcd(a: u128, b: u128) -> u128 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// The conjunction of `cs` has no integer solution, as far as elimination can tell.
pub(crate) fn unsat(cs: &[Lin]) -> bool {
    const LIMIT: usize = 4000;
    let mut cs: Vec<Lin> = cs.iter().cloned().map(Lin::tighten).collect();
    loop {
        if cs.iter().any(|c| c.terms.is_empty() && c.k < 0) {
            return true;
        }
        cs.retain(|c| !c.terms.is_empty());
        cs.sort_by(|a, b| (&a.terms, a.k).cmp(&(&b.terms, b.k)));
        cs.dedup();
        let Some(t) = cs.first().and_then(|c| c.terms.keys().next().cloned()) else {
            return false;
        };
        let (mut pos, mut neg, mut rest) = (Vec::new(), Vec::new(), Vec::new());
        for c in cs {
            match c.terms.get(&t).copied() {
                Some(a) if a > 0 => pos.push((a, c)),
                // A coefficient of `i128::MIN` has no positive counterpart: dropping the
                // constraint only weakens the system.
                Some(a) => neg.extend(a.checked_neg().map(|a| (a, c))),
                None => rest.push(c),
            }
        }
        if pos.len() * neg.len() + rest.len() > LIMIT {
            return false;
        }
        for (a, p) in &pos {
            for (b, n) in &neg {
                // A combination that overflows is dropped: fewer constraints can only make
                // `unsat` answer false, which every caller reads as "not proven".
                rest.extend(combine(p, *b, n, *a));
            }
        }
        cs = rest;
    }
}

/// `b * p + a * n`, tightened: one Fourier-Motzkin combination, or `None` on overflow.
fn combine(p: &Lin, b: i128, n: &Lin, a: i128) -> Option<Lin> {
    Some(p.scale(b)?.add(&n.scale(a)?)?.tighten())
}

#[derive(Clone, Default)]
struct Facts {
    lin: Vec<Lin>,
    /// `(dict, key)` pairs known present; a key is `n:<name>` or `s:<text>`.
    keys: Vec<(String, String)>,
    /// Disjunctions, each alternative a conjunction; goals split over them (R605).
    ors: Vec<Vec<Vec<Lin>>>,
}

impl Facts {
    /// Forgets `name`, keeping what its facts imply about other terms (R760).
    fn kill(&mut self, name: &str) {
        let (v, l) = (var(name), len(name));
        let lin = std::mem::take(&mut self.lin);
        self.lin = project(project(lin, &v), &l);
        self.ors
            .retain(|d| !d.iter().flatten().any(|c| c.mentions(&v) || c.mentions(&l)));
        let k = format!("n:{name}");
        self.keys.retain(|(d, key)| d != name && *key != k);
    }

    /// What holds on both paths: a fact of either that the other implies (R762).
    fn meet(a: Facts, b: &Facts) -> Facts {
        let mut lin: Vec<Lin> = a
            .lin
            .iter()
            .filter(|c| b.lin.contains(c) || b.implies(c))
            .cloned()
            .collect();
        for c in &b.lin {
            if !lin.contains(c) && a.implies(c) {
                lin.push(c.clone());
            }
        }
        Facts {
            lin,
            keys: a.keys.into_iter().filter(|k| b.keys.contains(k)).collect(),
            ors: a.ors.into_iter().filter(|d| b.ors.contains(d)).collect(),
        }
    }

    /// Every case of these facts implies `c >= 0`.
    fn implies(&self, c: &Lin) -> bool {
        self.cases().iter().all(|case| {
            let mut all = with_lens(case, c);
            all.extend(Lin::konst(-1).sub(c));
            unsat(&all)
        })
    }

    /// Adds `alts` as a disjunction; an alternative that says nothing makes it vacuous.
    fn disjoin(&mut self, alts: Vec<Vec<Lin>>) {
        if alts.len() > 1 && alts.len() <= CASES && alts.iter().all(|a| !a.is_empty()) {
            self.ors.push(alts);
        }
    }

    /// Replaces `t` with `by` in every fact. A fact whose substitution overflows is dropped;
    /// inside a disjunction only that conjunct goes, never the alternative, so what is left
    /// is weaker, not stronger.
    fn subst(&mut self, t: &str, by: &Lin) {
        self.lin = self.lin.iter().filter_map(|c| c.subst(t, by)).collect();
        for d in &mut self.ors {
            for alt in d.iter_mut() {
                *alt = alt.iter().filter_map(|c| c.subst(t, by)).collect();
            }
        }
    }

    /// The conjunctions a goal is decided under: `lin` with one alternative of each
    /// disjunction, taking disjunctions in order while there are at most `CASES`.
    fn cases(&self) -> Vec<Vec<Lin>> {
        let mut out = vec![self.lin.clone()];
        for d in &self.ors {
            if out.len() * d.len() > CASES {
                continue;
            }
            out = out
                .iter()
                .flat_map(|c| {
                    d.iter().map(move |alt| {
                        let mut c = c.clone();
                        c.extend(alt.iter().cloned());
                        c
                    })
                })
                .collect();
        }
        out
    }
}

const CASES: usize = 8;

/// Eliminates `t` from `cs` by one Fourier-Motzkin step; past `LIMIT` derived facts, drops them.
fn project(cs: Vec<Lin>, t: &str) -> Vec<Lin> {
    const LIMIT: usize = 64;
    let (with, mut out): (Vec<Lin>, Vec<Lin>) = cs.into_iter().partition(|c| c.mentions(t));
    let (pos, neg): (Vec<&Lin>, Vec<&Lin>) = with.iter().partition(|c| c.terms[t] > 0);
    if pos.len() * neg.len() > LIMIT {
        return out;
    }
    for p in &pos {
        for n in &neg {
            let Some(c) = n.terms[t]
                .checked_neg()
                .and_then(|b| combine(p, b, n, p.terms[t]))
            else {
                continue;
            };
            if !(c.terms.is_empty() && c.k >= 0) && !out.contains(&c) {
                out.push(c);
            }
        }
    }
    out
}

/// `cs` with every list length that they or `extra` mention known non-negative.
pub(crate) fn with_lens(cs: &[Lin], extra: &Lin) -> Vec<Lin> {
    let mut out = cs.to_vec();
    for c in cs.iter().chain([extra]) {
        for t in c.terms.keys().filter(|t| t.starts_with("len:")) {
            out.push(Lin::term(t.clone()));
        }
    }
    out
}

pub(crate) fn var(n: &str) -> String {
    format!("v:{n}")
}

pub(crate) fn len(n: &str) -> String {
    format!("len:{n}")
}

/// The `x` of `len(x)` or `x.len()`.
fn len_operand<'a>(f: &'a j::Expr, args: &'a [j::Arg]) -> Option<&'a j::Expr> {
    match (&f.kind, args) {
        (K::Name(n), [a]) if n == "len" => match &a.kind {
            j::ArgKind::Expr(x) => Some(x),
            _ => None,
        },
        (K::Attr(x, m, _), []) if m == "len" => Some(x),
        _ => None,
    }
}

/// `a >= b` as a constraint; `None` when it overflows, and a fact that cannot be stated is
/// dropped, which only weakens what is known (#2921).
fn ge(a: &Lin, b: &Lin) -> Option<Lin> {
    a.sub(b)
}

/// `a > b` as `a - b - 1 >= 0`.
fn gt(a: &Lin, b: &Lin) -> Option<Lin> {
    ge(a, b)?.sub(&Lin::konst(1))
}

/// `a == b` as the constraints of it that can be stated.
fn eq(a: &Lin, b: &Lin) -> Vec<Lin> {
    ge(a, b).into_iter().chain(ge(b, a)).collect()
}

mod prove;
mod refined;
mod weaker;
pub(crate) use prove::{Inherited, Pres, Prove, pres};

struct Solver<'a> {
    sites: &'a HashMap<Span, Site>,
    prove: Option<Prove<'a>>,
    release: bool,
    fresh: usize,
    out: Vec<Finding>,
    /// The loops being analyzed, innermost last.
    edges: Vec<Edges>,
}

/// What reaches the head of a loop other than the end of its body.
#[derive(Default)]
struct Edges {
    /// The facts at each `continue` to the loop.
    facts: Vec<Facts>,
    /// A labelled `continue` may target the loop; its facts are not tracked.
    unknown: bool,
}

pub(crate) use weaker::stricter;

pub(crate) fn check(
    stmts: &[j::Stmt],
    sites: &HashMap<Span, Site>,
    release: bool,
    prove: Option<(Prove<'_>, Span)>,
) -> Vec<Finding> {
    let (prove, end) = prove.unzip();
    let mut s = Solver {
        sites,
        prove,
        release,
        fresh: 0,
        out: Vec::new(),
        edges: Vec::new(),
    };
    let mut f = Facts::default();
    s.entry(&mut f);
    let f = s.stmts(stmts, f);
    if let Some(end) = end
        && !exits(stmts)
    {
        s.returns(end, None, &f);
    }
    s.out
}

fn exits(stmts: &[j::Stmt]) -> bool {
    matches!(
        stmts.last().map(|s| &s.kind),
        Some(
            j::StmtKind::Return(_)
                | j::StmtKind::Fail(_)
                | j::StmtKind::Become(_)
                | j::StmtKind::Unreachable
                | j::StmtKind::Break
                | j::StmtKind::Continue
        )
    )
}

impl Solver<'_> {
    fn fresh(&mut self) -> String {
        self.fresh += 1;
        format!("t:{}", self.fresh)
    }

    /// `e` as a linear value, with the facts that bound the fresh terms it introduced.
    fn lin(&mut self, e: &j::Expr, side: &mut Vec<Lin>) -> Option<Lin> {
        Some(match &e.kind {
            K::Lit(j::Lit::Int(s)) => Lin::konst(s.replace('_', "").parse().ok()?),
            K::Name(n) => Lin::term(var(n)),
            K::Unary("-", x) => Lin::default().sub(&self.lin(x, side)?)?,
            K::Unary("+", x) => self.lin(x, side)?,
            K::Binary("+", a, b) => self.lin(a, side)?.add(&self.lin(b, side)?)?,
            K::Binary("-", a, b) => self.lin(a, side)?.sub(&self.lin(b, side)?)?,
            K::Binary("*", a, b) => {
                let (x, y) = (self.lin(a, side)?, self.lin(b, side)?);
                match (x.terms.is_empty(), y.terms.is_empty()) {
                    (true, _) => y.scale(x.k)?,
                    (_, true) => x.scale(y.k)?,
                    _ => return None,
                }
            }
            K::Binary(op @ ("&" | "%" | "//"), a, b) => {
                let c = self.lin(b, side)?;
                if !c.terms.is_empty() {
                    return None;
                }
                let c = c.k;
                let t = Lin::term(self.fresh());
                match *op {
                    "&" if c >= 0 => {
                        side.push(t.clone());
                        side.extend(Lin::konst(c).sub(&t));
                    }
                    "%" if c > 0 => {
                        side.push(t.clone());
                        side.extend(Lin::konst(c - 1).sub(&t));
                    }
                    "//" if c > 0 => {
                        let x = self.lin(a, side)?;
                        let ct = t.scale(c)?;
                        side.extend(ge(&x, &ct));
                        side.extend(ct.add(&Lin::konst(c - 1)).and_then(|hi| ge(&hi, &x)));
                    }
                    _ => return None,
                }
                t
            }
            // `old(p)` in an `ensures` is `p` on entry.
            K::Call(f, args) if matches!(&f.kind, K::Name(n) if n == "old") && args.len() == 1 => {
                match &args[0].kind {
                    j::ArgKind::Expr(j::Expr {
                        kind: K::Name(n), ..
                    }) => Lin::term(var(&format!("old_{n}"))),
                    _ => return None,
                }
            }
            K::Call(f, args) => match len_operand(f, args)?.kind {
                K::Name(ref n) => Lin::term(len(n)),
                _ => {
                    let t = Lin::term(self.fresh());
                    side.push(t.clone());
                    t
                }
            },
            _ => return None,
        })
    }

    /// The facts `e == pos` gives, keeping only what is a conjunction.
    fn assume(&mut self, e: &j::Expr, pos: bool, into: &mut Facts) {
        match &e.kind {
            K::Not(x) => self.assume(x, !pos, into),
            K::Binary("and", a, b) if pos => {
                self.assume(a, true, into);
                self.assume(b, true, into);
            }
            K::Binary("or", a, b) if !pos => {
                self.assume(a, false, into);
                self.assume(b, false, into);
            }
            K::Binary(op @ ("or" | "and"), a, b) => {
                let pos_or = *op == "or";
                let (mut fa, mut fb) = (Facts::default(), Facts::default());
                self.assume(a, pos_or, &mut fa);
                self.assume(b, pos_or, &mut fb);
                into.disjoin(fa.cases().into_iter().chain(fb.cases()).collect());
            }
            // A list as a condition (N15) is `len(xs) > 0`.
            K::Name(n) if self.sites.get(&e.span) == Some(&Site::List) => {
                let l = Lin::term(len(n));
                into.lin.extend(if pos {
                    l.sub(&Lin::konst(1))
                } else {
                    Lin::default().sub(&l)
                });
            }
            K::Compare(op @ ("in" | "not in"), k, d) => {
                if (*op == "in") == pos
                    && let (K::Name(dn), Some(key)) = (&d.kind, key_of(k))
                {
                    into.keys.push((dn.clone(), key));
                }
            }
            K::Compare(op, a, b) => {
                let mut side = Vec::new();
                let (Some(x), Some(y)) = (self.lin(a, &mut side), self.lin(b, &mut side)) else {
                    return;
                };
                let op = if pos {
                    *op
                } else {
                    match *op {
                        "<" => ">=",
                        "<=" => ">",
                        ">" => "<=",
                        ">=" => "<",
                        "==" => "!=",
                        "!=" => "==",
                        _ => return,
                    }
                };
                // A constraint that overflows is left out.
                if op == "!=" {
                    into.lin.extend(side);
                    into.disjoin(vec![
                        gt(&x, &y).into_iter().collect(),
                        gt(&y, &x).into_iter().collect(),
                    ]);
                    return;
                }
                let cs: Vec<Lin> = match op {
                    "<" => gt(&y, &x).into_iter().collect(),
                    "<=" => ge(&y, &x).into_iter().collect(),
                    ">" => gt(&x, &y).into_iter().collect(),
                    ">=" => ge(&x, &y).into_iter().collect(),
                    "==" => eq(&x, &y),
                    _ => return,
                };
                into.lin.extend(side);
                into.lin.extend(cs);
            }
            _ => {}
        }
    }

    fn stmts(&mut self, stmts: &[j::Stmt], mut f: Facts) -> Facts {
        for s in stmts {
            f = self.stmt(s, f);
        }
        f
    }

    fn block(&mut self, stmts: &[j::Stmt], f: Facts) -> Option<Facts> {
        let out = self.stmts(stmts, f);
        (!exits(stmts)).then_some(out)
    }

    /// The facts at the end of a loop body, and what else reaches the loop head.
    fn body(&mut self, stmts: &[j::Stmt], f: Facts) -> (Option<Facts>, Edges) {
        self.edges.push(Edges::default());
        let end = self.block(stmts, f);
        let edges = self.edges.pop().unwrap_or_default();
        (end, edges)
    }

    fn stmt(&mut self, s: &j::Stmt, mut f: Facts) -> Facts {
        use j::StmtKind as S;
        match &s.kind {
            S::Expr(e) | S::Become(e) | S::Fail(e) | S::Yield(e) => self.expr(e, &mut f),
            S::Return(e) => {
                if let Some(e) = e {
                    self.expr(e, &mut f);
                }
                self.returns(s.span, e.as_ref(), &f);
            }
            S::Continue => {
                if let Some(e) = self.edges.last_mut() {
                    e.facts.push(f.clone());
                }
            }
            S::ContinueTo(_) => self.edges.iter_mut().for_each(|e| e.unknown = true),
            S::Ghost { .. }
            | S::Break
            | S::BreakTo(_)
            | S::Pass
            | S::Unreachable
            | S::Reveal(_) => {}
            S::Bind {
                target,
                target_span,
                value,
                ..
            } => {
                let t = j::Expr {
                    kind: K::Name(target.clone()),
                    span: *target_span,
                    paren: false,
                };
                self.assign(&t, value, &mut f);
                self.result(&t, value, &mut f);
            }
            S::Assert(e) => {
                self.expr(e, &mut f);
                self.assertion(e, &f);
                self.assume(e, true, &mut f);
            }
            S::Unsafe(body) => return self.stmts(body, f),
            // Stage-0 control is resolved during lowering; its bodies are not analyzed here.
            S::StageIf { then, els, .. } => {
                for n in assigned(then, self.sites)
                    .into_iter()
                    .chain(els.iter().flat_map(|b| assigned(b, self.sites)))
                {
                    f.kill(&n);
                }
            }
            S::StageFor { body, .. } => {
                for n in assigned(body, self.sites) {
                    f.kill(&n);
                }
            }
            S::Asm { args, .. } => {
                for a in args {
                    if let j::AsmArg::Operand { dir, value, .. } = a {
                        self.expr(value, &mut f);
                        if dir != "in" {
                            self.target(value, &mut f);
                        }
                    }
                }
            }
            S::Assign { target, value, .. } => {
                self.assign(target, value, &mut f);
                self.result(target, value, &mut f);
            }
            S::AugAssign { target, op, value } if matches!(target.kind, K::Name(_)) => {
                let bin = j::Expr {
                    kind: K::Binary(
                        op.trim_end_matches('='),
                        Box::new(target.clone()),
                        Box::new(value.clone()),
                    ),
                    span: value.span,
                    paren: false,
                };
                self.assign(target, &bin, &mut f);
            }
            S::AugAssign { target, value, .. } => {
                self.expr(value, &mut f);
                // R438: a missing key gets the default first.
                if let K::Index(b, k) = &target.kind
                    && let (K::Name(d), Some(key)) = (&b.kind, key_of(k))
                    && self.sites.get(&target.span) == Some(&Site::Dict)
                {
                    f.keys.push((d.clone(), key));
                }
                self.target(target, &mut f);
            }
            S::If { arms, els } => {
                let mut rest = f;
                let mut outs = Vec::new();
                for (c, b) in arms {
                    self.expr(c, &mut rest);
                    let mut then = rest.clone();
                    self.assume(c, true, &mut then);
                    outs.extend(self.block(&b.stmts, then));
                    self.assume(c, false, &mut rest);
                }
                match els {
                    Some(b) => outs.extend(self.block(&b.stmts, rest)),
                    None => outs.push(rest),
                }
                return meet_all(outs);
            }
            S::While {
                cond,
                contracts,
                body,
                ..
            } => {
                let changed = assigned(body, self.sites);
                let entry = f.clone();
                let mut kept: Vec<Lin> = if continues(body) {
                    Vec::new()
                } else {
                    f.lin
                        .iter()
                        .filter(|c| {
                            changed
                                .iter()
                                .any(|n| c.mentions(&var(n)) || c.mentions(&len(n)))
                        })
                        .cloned()
                        .collect()
                };
                for n in &changed {
                    f.kill(n);
                }
                // R763: the candidates the body preserves are invariants; findings come
                // only from the final pass below.
                let seen = self.out.len();
                while !kept.is_empty() {
                    let mut inside = f.clone();
                    inside.lin.extend(kept.iter().cloned());
                    self.expr(cond, &mut inside);
                    self.assume(cond, true, &mut inside);
                    let Some(end) = self.body(body, inside).0 else {
                        break;
                    };
                    let n = kept.len();
                    kept.retain(|c| end.implies(c));
                    if kept.len() == n {
                        break;
                    }
                }
                self.out.truncate(seen);
                f.lin.extend(kept);
                if !self.release {
                    for c in contracts {
                        if let j::LoopContract::Invariant(e) = c {
                            self.assume(e, true, &mut f);
                        }
                    }
                }
                self.expr(cond, &mut f);
                let mut inside = f.clone();
                self.assume(cond, true, &mut inside);
                if self.prove.is_some() {
                    for c in contracts {
                        if let j::LoopContract::Invariant(e) = c {
                            self.assume(e, true, &mut inside);
                        }
                    }
                }
                let measures = self.measures(contracts, &mut inside);
                let (end, edges) = self.body(body, inside);
                self.loop_clauses(contracts, &entry, end.as_ref(), &edges, &measures);
                if !breaks(body) {
                    self.assume(cond, false, &mut f);
                }
            }
            S::For {
                target, iter, body, ..
            } => {
                self.expr(iter, &mut f);
                let changed = assigned(body, self.sites);
                let mut inside = f.clone();
                for n in changed.iter().chain(target) {
                    inside.kill(n);
                }
                self.loop_facts(target, iter, &changed, &mut inside);
                self.body(body, inside);
                for n in changed.iter().chain(target) {
                    f.kill(n);
                }
            }
            S::Match { scrutinee, cases } => {
                self.expr(scrutinee, &mut f);
                let changed: Vec<String> = cases
                    .iter()
                    .flat_map(|c| assigned(&c.body.stmts, self.sites))
                    .collect();
                let mut outs = Vec::new();
                for c in cases {
                    let mut g = f.clone();
                    for n in pat_names(&c.pat) {
                        g.kill(&n);
                    }
                    if let Some(guard) = &c.guard {
                        self.expr(guard, &mut g);
                        self.assume(guard, true, &mut g);
                    }
                    outs.extend(self.block(&c.body.stmts, g));
                }
                let mut out = meet_all(outs);
                for n in &changed {
                    out.kill(n);
                }
                return out;
            }
            S::With { body, .. } => return self.stmts(&body.stmts, f),
            S::Par { body, .. } => {
                let stmts = match body {
                    j::ParBody::Block(b) => b,
                    j::ParBody::For { body, .. } => body,
                };
                self.stmts(stmts, f.clone());
                for n in assigned(stmts, self.sites) {
                    f.kill(&n);
                }
            }
            S::Select(arms) => {
                for a in arms {
                    self.stmts(&a.body.stmts, f.clone());
                    for n in assigned(&a.body.stmts, self.sites) {
                        f.kill(&n);
                    }
                }
            }
        }
        f
    }

    fn loop_facts(
        &mut self,
        target: &[String],
        iter: &j::Expr,
        changed: &HashSet<String>,
        f: &mut Facts,
    ) {
        let K::Call(callee, args) = &iter.kind else {
            return;
        };
        let K::Name(fun) = &callee.kind else {
            return;
        };
        let xs: Vec<&j::Expr> = args
            .iter()
            .filter_map(|a| match (&a.name, &a.kind) {
                (None, j::ArgKind::Expr(x)) => Some(x),
                _ => None,
            })
            .collect();
        let stable = |l: &Lin| {
            l.terms
                .keys()
                .all(|t| !changed.iter().any(|n| *t == var(n) || *t == len(n)))
        };
        let i = Lin::term(var(&target[0]));
        match (fun.as_str(), xs.as_slice(), target.len()) {
            ("range", [b], 1) | ("range", [_, b], 1) => {
                let lo = match xs.as_slice() {
                    [a, _] => {
                        let mut side = Vec::new();
                        self.lin(a, &mut side).filter(stable).map(|l| (l, side))
                    }
                    _ => Some((Lin::konst(0), Vec::new())),
                };
                if let Some((lo, side)) = lo {
                    f.lin.extend(side);
                    f.lin.extend(ge(&i, &lo));
                }
                let mut side = Vec::new();
                if let Some(hi) = self.lin(b, &mut side).filter(stable) {
                    f.lin.extend(side);
                    f.lin.extend(gt(&hi, &i));
                }
            }
            ("enumerate", [x], 2) => {
                if let K::Name(n) = &x.kind
                    && !changed.contains(n)
                {
                    f.lin.push(i.clone());
                    f.lin.extend(gt(&Lin::term(len(n)), &i));
                }
            }
            _ => {}
        }
    }

    fn assign(&mut self, target: &j::Expr, value: &j::Expr, f: &mut Facts) {
        self.expr(value, f);
        if let K::Index(b, k) = &target.kind
            && let K::Name(d) = &b.kind
            && self.sites.get(&target.span) != Some(&Site::List)
        {
            self.expr(k, f);
            if let Some(key) = key_of(k) {
                f.keys.push((d.clone(), key));
            }
            return;
        }
        let K::Name(n) = &target.kind else {
            self.target(target, f);
            return;
        };
        let mut side = Vec::new();
        let x = var(n);
        let val = self.lin(value, &mut side);
        // R761: after `x = x + d` the old `x` is the new one minus `d`.
        if let Some(v) = &val
            && v.terms.get(&x) == Some(&1)
            && side.iter().all(|c| !c.mentions(&x))
            && let Some(old) = v
                .sub(&Lin::term(x.clone()))
                .and_then(|d| Lin::term(x.clone()).sub(&d))
        {
            f.subst(&x, &old);
            f.lin.extend(side);
            let k = format!("n:{n}");
            f.keys.retain(|(_, key)| *key != k);
            return;
        }
        let val = val.filter(|l| !l.mentions(&x));
        let length = match &value.kind {
            K::List(xs) => Some(xs.len() as i128),
            _ => None,
        };
        f.kill(n);
        if let Some(v) = val {
            f.lin.extend(side);
            f.lin.extend(eq(&Lin::term(var(n)), &v));
        }
        if let Some(l) = length {
            f.lin.extend(eq(&Lin::term(len(n)), &Lin::konst(l)));
        }
    }

    /// A write to `t`: its indices are checked, and its root loses its facts.
    fn target(&mut self, t: &j::Expr, f: &mut Facts) {
        match &t.kind {
            K::Name(n) => f.kill(n),
            K::Tuple(xs) => xs.iter().for_each(|x| self.target(x, f)),
            K::Index(..) if self.sites.get(&t.span) == Some(&Site::List) => self.expr(t, f),
            K::Index(..) | K::Attr(..) => {
                self.expr(t, f);
                if let Some(r) = root(t) {
                    f.kill(r);
                }
            }
            _ => {}
        }
    }

    /// Checks every index in `e`, in evaluation order, and applies the effects of its calls.
    fn expr(&mut self, e: &j::Expr, f: &mut Facts) {
        match &e.kind {
            K::Stage(_) => {}
            K::Index(b, k) => {
                self.expr(b, f);
                self.expr(k, f);
                match self.sites.get(&e.span) {
                    Some(Site::List) => self.index(e.span, b, k, f),
                    Some(Site::Array(dims)) => {
                        let parts = match &k.kind {
                            K::Tuple(xs) => xs.iter().collect(),
                            _ => vec![&**k],
                        };
                        for (x, &d) in parts.into_iter().zip(dims) {
                            let mut side = Vec::new();
                            match self.lin(x, &mut side) {
                                Some(i) => self.in_bounds(x.span, i, Lin::konst(d.into()), side, f),
                                None => self.unknown(
                                    x.span,
                                    &yan_diag::message("bounds.index_outside_linear", &[]),
                                ),
                            }
                        }
                    }
                    Some(Site::Dict) => {
                        let known = matches!((&b.kind, key_of(k)), (K::Name(d), Some(key)) if f.keys.contains(&(d.clone(), key.clone())));
                        if !known {
                            self.unknown(e.span, &yan_diag::message("bounds.key_may_missing", &[]));
                        }
                    }
                    Some(Site::Where(_) | Site::Unread) | None => {}
                }
            }
            K::Binary(op @ ("and" | "or"), a, b) => {
                self.expr(a, f);
                let mut g = f.clone();
                self.assume(a, *op == "and", &mut g);
                self.expr(b, &mut g);
            }
            K::Cond { then, cond, els } => {
                self.expr(cond, f);
                let mut g = f.clone();
                self.assume(cond, true, &mut g);
                self.expr(then, &mut g);
                let mut g = f.clone();
                self.assume(cond, false, &mut g);
                self.expr(els, &mut g);
            }
            K::Call(callee, args) => {
                self.calls(e.span, callee, args, f);
                match self.sites.get(&e.span) {
                    Some(Site::Where(pred)) => self.refined(e.span, &pred.clone(), args, f),
                    Some(Site::Unread) => self.where_kept(e.span),
                    _ => {}
                }
                if let K::Attr(b, _, _) = &callee.kind {
                    self.expr(b, f);
                } else {
                    self.expr(callee, f);
                }
                for a in args {
                    match &a.kind {
                        j::ArgKind::Expr(x) | j::ArgKind::Become(x) => self.expr(x, f),
                        j::ArgKind::Ref(x) => {
                            self.expr(x, f);
                            if let Some(r) = root(x) {
                                f.kill(r);
                            }
                        }
                    }
                }
                if let K::Attr(b, m, _) = &callee.kind
                    && let K::Name(n) = &b.kind
                {
                    let l = len(n);
                    // The old length in terms of the new one; `len + d` cannot overflow.
                    let by = |d: i128| Lin {
                        terms: BTreeMap::from([(l.clone(), 1)]),
                        k: d,
                    };
                    match m.as_str() {
                        "append" | "push" => f.subst(&l, &by(-1)),
                        "pop" => f.subst(&l, &by(1)),
                        "insert" | "extend" | "remove" | "clear" | "sort" | "reverse" | "add"
                        | "discard" | "setdefault" | "update" => f.kill(n),
                        _ => {}
                    }
                }
            }
            K::Attr(b, _, _) | K::Reflect(b, _) | K::Try(b) | K::Unary(_, b) | K::Not(b) => {
                self.expr(b, f)
            }
            K::Binary(_, a, b) | K::Compare(_, a, b) => {
                self.expr(a, f);
                self.expr(b, f);
            }
            K::Tuple(xs) | K::List(xs) | K::Set(xs) => xs.iter().for_each(|x| self.expr(x, f)),
            K::Dict(kvs) => kvs.iter().for_each(|(k, v)| {
                self.expr(k, f);
                self.expr(v, f);
            }),
            K::FStr { pieces, .. } => {
                for p in pieces {
                    if let j::FPiece::Expr(x, _) = p {
                        self.expr(x, f);
                    }
                }
            }
            K::Slice(b, parts, _) => {
                self.expr(b, f);
                parts.iter().flatten().for_each(|x| self.expr(x, f));
                if let K::Name(n) = &b.kind {
                    self.constant_slice(e.span, n, parts, f);
                }
            }
            K::Reify(b) | K::Cast(b, _) => self.expr(b, f),
            K::Fallback(x, fb) => {
                self.expr(x, f);
                if let j::Fallback::Value(v) | j::Fallback::Bind(_, v) | j::Fallback::Fail(v) =
                    &**fb
                {
                    let mut g = f.clone();
                    self.expr(v, &mut g);
                }
            }
            K::Name(_) | K::Lit(_) | K::Hole | K::Wild | K::Comp { .. } | K::Lambda(..) => {}
        }
    }

    fn index(&mut self, at: Span, b: &j::Expr, k: &j::Expr, f: &Facts) {
        let mut side = Vec::new();
        let n = match &b.kind {
            K::Name(n) => Lin::term(len(n)),
            _ => {
                let t = Lin::term(self.fresh());
                side.push(t.clone());
                t
            }
        };
        let negative = matches!(&k.kind, K::Lit(j::Lit::Int(s)) if s.starts_with('-'));
        let Some(i) = self
            .lin(k, &mut side)
            .and_then(|i| if negative { n.add(&i) } else { Some(i) })
        else {
            self.unknown(at, &yan_diag::message("bounds.index_outside_linear", &[]));
            return;
        };
        self.in_bounds(at, i, n, side, f);
    }

    /// E501 when `0 <= i < n` fails in every live case, W820 when some case cannot prove it.
    fn in_bounds(&mut self, at: Span, i: Lin, n: Lin, side: Vec<Lin>, f: &Facts) {
        let last = n.sub(&Lin::konst(1));
        let (mut live, mut refuted, mut proven) = (0, 0, 0);
        for case in f.cases() {
            let mut base = case;
            base.extend(side.iter().cloned());
            for c in base.clone().iter().chain([&n]) {
                for t in c.terms.keys().filter(|t| t.starts_with("len:")) {
                    base.push(Lin::term(t.clone()));
                }
            }
            if unsat(&base) {
                continue;
            }
            let with = |extra: Vec<Lin>| {
                let mut cs = base.clone();
                cs.extend(extra);
                unsat(&cs)
            };
            live += 1;
            // A constraint that overflows is left out of its query: `unsat` of fewer
            // constraints still proves what it proves, and proves less.
            if with(
                [Some(i.clone()), last.as_ref().and_then(|l| ge(l, &i))]
                    .into_iter()
                    .flatten()
                    .collect(),
            ) {
                refuted += 1;
            } else if with(ge(&Lin::konst(-1), &i).into_iter().collect())
                && with(ge(&i, &n).into_iter().collect())
            {
                proven += 1;
            }
        }
        if live > 0 && refuted == live {
            self.out.push(Finding {
                code: "E501",
                span: at,
                message: yan_diag::message("E501.index_always_out", &[]),
            });
        } else if proven < live {
            self.unknown(at, &yan_diag::message("bounds.solver_prove_index", &[]));
        }
    }

    /// W807: a literal slice bound past the end in every live case; the slice clamps, so it is a lint.
    fn constant_slice(&mut self, at: Span, xs: &str, parts: &[Option<Box<j::Expr>>], f: &Facts) {
        let n = Lin::term(len(xs));
        let bounds: Vec<i128> = parts
            .iter()
            .take(2)
            .flatten()
            .filter_map(|p| match &p.kind {
                K::Lit(j::Lit::Int(s)) => s.parse().ok(),
                _ => None,
            })
            .filter(|k| *k > 0)
            .collect();
        let Some(&k) = bounds.iter().max() else {
            return;
        };
        let (mut live, mut past) = (0, 0);
        for mut case in f.cases() {
            case.push(n.clone());
            if unsat(&case) {
                continue;
            }
            live += 1;
            case.extend(ge(&n, &Lin::konst(k)));
            if unsat(&case) {
                past += 1;
            }
        }
        if live > 0 && past == live {
            self.out.push(Finding {
                code: "W807",
                span: at,
                message: yan_diag::message(
                    "W807.slice_bound_past",
                    &[("k", &k.to_string()), ("xs", xs)],
                ),
            });
        }
    }

    /// W820 for the check of a `where` clause.
    fn where_kept(&mut self, at: Span) {
        let why = yan_diag::message("bounds.where_unknown", &[]);
        self.out.push(Finding {
            code: "W820",
            span: at,
            message: yan_diag::message("W820.where_check_kept", &[("why", &why)]),
        });
    }

    fn unknown(&mut self, at: Span, why: &str) {
        self.out.push(Finding {
            code: "W820",
            span: at,
            message: yan_diag::message("W820.bounds_check_kept", &[("why", why)]),
        });
    }
}

fn meet_all(outs: Vec<Facts>) -> Facts {
    let mut it = outs.into_iter();
    match it.next() {
        None => Facts::default(),
        Some(first) => it.fold(first, |a, b| Facts::meet(a, &b)),
    }
}

fn key_of(e: &j::Expr) -> Option<String> {
    match &e.kind {
        K::Name(n) => Some(format!("n:{n}")),
        K::Lit(j::Lit::Str { value, .. }) => Some(format!("s:{value}")),
        _ => None,
    }
}

fn root(e: &j::Expr) -> Option<&str> {
    match &e.kind {
        K::Name(n) => Some(n),
        K::Index(b, _) | K::Attr(b, _, _) => root(b),
        _ => None,
    }
}

pub(crate) fn pat_names(p: &j::Pat) -> Vec<String> {
    let mut out = Vec::new();
    fn go(p: &j::Pat, out: &mut Vec<String>) {
        match p {
            j::Pat::Tuple(ps) => ps.iter().for_each(|p| go(p, out)),
            j::Pat::As(p, n) => {
                out.push(n.clone());
                go(p, out);
            }
            j::Pat::Path { path, args: None } if path.len() == 1 => out.push(path[0].clone()),
            j::Pat::Path { args: Some(xs), .. } => xs.iter().for_each(|(_, p)| go(p, out)),
            j::Pat::Path { .. } | j::Pat::Wild | j::Pat::Lit(_) => {}
        }
    }
    go(p, &mut out);
    out
}

/// `stmts` may continue the loop they are in, or an outer one.
fn continues(stmts: &[j::Stmt]) -> bool {
    use j::StmtKind as S;
    stmts.iter().any(|s| match &s.kind {
        S::Continue | S::ContinueTo(_) => true,
        S::If { arms, els } => {
            arms.iter().any(|(_, b)| continues(&b.stmts))
                || els.as_ref().is_some_and(|b| continues(&b.stmts))
        }
        S::Match { cases, .. } => cases.iter().any(|c| continues(&c.body.stmts)),
        S::With { body, .. } => continues(&body.stmts),
        S::Unsafe(body) => continues(body),
        S::While { body, .. } | S::For { body, .. } => continues_to(body),
        _ => false,
    })
}

/// `stmts` hold a labelled `continue`, which may target a loop outside them.
fn continues_to(stmts: &[j::Stmt]) -> bool {
    use j::StmtKind as S;
    stmts.iter().any(|s| match &s.kind {
        S::ContinueTo(_) => true,
        S::If { arms, els } => {
            arms.iter().any(|(_, b)| continues_to(&b.stmts))
                || els.as_ref().is_some_and(|b| continues_to(&b.stmts))
        }
        S::Match { cases, .. } => cases.iter().any(|c| continues_to(&c.body.stmts)),
        S::With { body, .. } => continues_to(&body.stmts),
        S::Unsafe(body) | S::While { body, .. } | S::For { body, .. } => continues_to(body),
        _ => false,
    })
}

fn breaks(stmts: &[j::Stmt]) -> bool {
    use j::StmtKind as S;
    stmts.iter().any(|s| match &s.kind {
        S::Break | S::BreakTo(_) => true,
        S::If { arms, els } => {
            arms.iter().any(|(_, b)| breaks(&b.stmts))
                || els.as_ref().is_some_and(|b| breaks(&b.stmts))
        }
        S::Match { cases, .. } => cases.iter().any(|c| breaks(&c.body.stmts)),
        S::With { body, .. } => breaks(&body.stmts),
        _ => false,
    })
}

/// Std methods that only read their receiver.
const READS: [&str; 16] = [
    "copy",
    "get",
    "index",
    "keys",
    "values",
    "items",
    "contains",
    "contains_key",
    "split",
    "splitlines",
    "partition",
    "strip",
    "upper",
    "lower",
    "startswith",
    "endswith",
];

/// Every name that `stmts` assigns or passes `&`, or calls a mutating method on.
fn assigned(stmts: &[j::Stmt], sites: &HashMap<Span, Site>) -> HashSet<String> {
    let mut out = HashSet::new();
    fn target(t: &j::Expr, sites: &HashMap<Span, Site>, out: &mut HashSet<String>) {
        match &t.kind {
            K::Tuple(xs) => xs.iter().for_each(|x| target(x, sites, out)),
            // A store to a list element keeps every length.
            K::Index(..) if sites.get(&t.span) == Some(&Site::List) => {}
            _ => {
                if let Some(r) = root(t) {
                    out.insert(r.to_owned());
                }
            }
        }
    }
    fn expr(e: &j::Expr, out: &mut HashSet<String>) {
        crate::lower::walk(e, &mut |x| {
            let K::Call(callee, args) = &x.kind else {
                return;
            };
            if let K::Attr(b, m, _) = &callee.kind
                && !READS.contains(&m.as_str())
                && let Some(r) = root(b)
            {
                out.insert(r.to_owned());
            }
            for a in args {
                if let j::ArgKind::Ref(x) = &a.kind
                    && let Some(r) = root(x)
                {
                    out.insert(r.to_owned());
                }
            }
        });
    }
    fn go(stmts: &[j::Stmt], sites: &HashMap<Span, Site>, out: &mut HashSet<String>) {
        use j::StmtKind as S;
        for s in stmts {
            match &s.kind {
                S::Assign {
                    target: t, value, ..
                }
                | S::AugAssign {
                    target: t, value, ..
                } => {
                    target(t, sites, out);
                    expr(value, out);
                }
                S::Ghost { name, .. } => {
                    out.insert(name.clone());
                }
                S::Bind { target, value, .. } => {
                    out.insert(target.clone());
                    expr(value, out);
                }
                S::Expr(e) | S::Become(e) | S::Fail(e) | S::Assert(e) => expr(e, out),
                S::Unsafe(body) | S::StageFor { body, .. } => go(body, sites, out),
                S::StageIf { then, els, .. } => {
                    go(then, sites, out);
                    if let Some(b) = els {
                        go(b, sites, out);
                    }
                }
                S::Asm { args, .. } => {
                    for a in args {
                        if let j::AsmArg::Operand { dir, value, .. } = a
                            && dir != "in"
                            && let K::Name(n) = &value.kind
                        {
                            out.insert(n.clone());
                        }
                    }
                }
                S::Return(e) => e.iter().for_each(|e| expr(e, out)),
                S::If { arms, els } => {
                    for (c, b) in arms {
                        expr(c, out);
                        go(&b.stmts, sites, out);
                    }
                    if let Some(b) = els {
                        go(&b.stmts, sites, out);
                    }
                }
                S::While { cond, body, .. } => {
                    expr(cond, out);
                    go(body, sites, out);
                }
                S::For {
                    target, iter, body, ..
                } => {
                    out.extend(target.iter().cloned());
                    expr(iter, out);
                    go(body, sites, out);
                }
                S::Match { scrutinee, cases } => {
                    expr(scrutinee, out);
                    for c in cases {
                        out.extend(pat_names(&c.pat));
                        go(&c.body.stmts, sites, out);
                    }
                }
                S::With { body, .. } => go(&body.stmts, sites, out),
                S::Par { body, .. } => match body {
                    j::ParBody::Block(b) => go(b, sites, out),
                    j::ParBody::For { body, .. } => go(body, sites, out),
                },
                _ => {}
            }
        }
    }
    go(stmts, sites, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn t(n: &str) -> Lin {
        Lin::term(n.to_owned())
    }

    #[test]
    fn arithmetic_is_checked() {
        // #2921: `-(-2**127)` and friends are `None`, never a panic or a wrapped constant.
        assert_eq!(Lin::konst(i128::MIN).scale(-1), None);
        assert_eq!(Lin::konst(i128::MAX).add(&Lin::konst(1)), None);
        assert_eq!(t("x").scale(i128::MIN).and_then(|l| l.scale(2)), None);
        // `sub` is exact whenever the difference fits, though `-o` alone would not.
        let d = Lin::konst(-1).sub(&Lin::konst(i128::MIN)).unwrap();
        assert_eq!(d, Lin::konst(i128::MAX));
        let e = Lin::konst(i128::MIN).sub(&t("m")).unwrap();
        assert_eq!((e.terms["m"], e.k), (-1, i128::MIN));
    }

    #[test]
    fn minimum_coefficient_does_not_panic() {
        let mut x = t("x").scale(i128::MIN).unwrap();
        x.k = 0;
        // gcd 2**127 is left untightened.
        assert_eq!(x.clone().tighten(), x);
        // `x * MIN >= 0` and `x - 1 >= 0` contradict, but eliminating would overflow: not proven.
        assert!(!unsat(&[x.clone(), t("x").sub(&Lin::konst(1)).unwrap()]));
        assert_eq!(project(vec![x, t("x")], "x"), Vec::<Lin>::new());
    }

    #[test]
    fn overflowing_combination_is_dropped_not_wrapped() {
        let x = t("x");
        // `x >= 2**127` (`x + MIN >= 0`) and `x <= MAX` (`MAX - x >= 0`): the sum `-1 >= 0`
        // fits and refutes.
        let above = x
            .sub(&Lin::konst(i128::MAX))
            .unwrap()
            .sub(&Lin::konst(1))
            .unwrap();
        assert_eq!(above.k, i128::MIN);
        assert!(unsat(&[
            above.clone(),
            Lin::konst(i128::MAX).sub(&x).unwrap()
        ]));
        // `x >= 2**127` and `x <= -2**127` (`-x + MIN >= 0`): the sum `MIN + MIN` overflows,
        // so the combination is dropped and nothing is proven.
        let below = Lin::konst(i128::MIN).sub(&x).unwrap();
        assert!(!unsat(&[above, below]));
    }
}
