//! Certificates written by hand against MIR written by hand (no prover exists yet, #4140): each
//! D4 instruction and each D3 rule with an accepted certificate and with forged or altered ones.

use std::collections::BTreeSet;

use yan_core::build_mode::BuildMode;
use yan_mir::{FuncId, Program};

use super::*;

/// The hypotheses `text` names, by value.
fn idx(o: &Obligation, text: &str) -> usize {
    let c: Constraint = text.parse().expect("a constraint");
    o.hyps.iter().position(|h| *h == c).unwrap_or_else(|| {
        panic!(
            "no hypothesis `{c}` in {:?} goal {}:\n{}",
            o.at,
            o.goal,
            listing(o)
        )
    })
}

fn listing(o: &Obligation) -> String {
    o.hyps
        .iter()
        .enumerate()
        .map(|(i, h)| format!("  h{i}: {h}\n"))
        .collect()
}

fn close_on(steps: Vec<Step>, at: usize) -> Derivation {
    Derivation {
        steps,
        end: End::Close(at),
    }
}

/// `combine` of the named facts, then `close`.
fn by(o: &Obligation, parts: &[(i128, &str)]) -> Derivation {
    let parts = parts.iter().map(|(k, t)| (*k, idx(o, t))).collect();
    close_on(vec![Step::Combine(parts)], o.hyps.len())
}

/// A one-step refutation found by trying every combination of at most three hypotheses with small
/// coefficients. A test helper standing in for the prover: the checker believes none of it.
fn brute(o: &Obligation) -> Option<Derivation> {
    let h = &o.hyps;
    if let Some(i) = h.iter().position(Constraint::is_contradiction) {
        return Some(close_on(vec![], i));
    }
    let coefs = |c: &Constraint| -> &'static [i128] {
        if c.eq {
            &[1, -1, 2, -2, 3, -3]
        } else {
            &[1, 2, 3]
        }
    };
    let n = h.len();
    let mut found = None;
    let mut try_parts = |parts: Vec<(i128, usize)>| {
        if found.is_some() {
            return;
        }
        let mut sum = LinExpr::constant(0);
        let mut eq = true;
        for (k, i) in &parts {
            let Some(s) = sum.add_scaled(&h[*i].expr, *k) else {
                return;
            };
            sum = s;
            eq &= h[*i].eq;
        }
        if (Constraint { expr: sum, eq }).is_contradiction() {
            found = Some(close_on(vec![Step::Combine(parts)], n));
        }
    };
    for i in 0..n {
        for j in i + 1..n {
            for &a in coefs(&h[i]) {
                for &b in coefs(&h[j]) {
                    try_parts(vec![(a, i), (b, j)]);
                }
            }
        }
    }
    for i in 0..n {
        for j in i + 1..n {
            for k in j + 1..n {
                for &a in coefs(&h[i]) {
                    for &b in coefs(&h[j]) {
                        for &c in coefs(&h[k]) {
                            try_parts(vec![(a, i), (b, j), (c, k)]);
                        }
                    }
                }
            }
        }
    }
    found
}

struct Case {
    p: Program,
    func: FuncId,
    fc: FuncCert,
}

const HEAD: &str = "mir 1\nmain fn0\n\n";

fn case(fns: &str) -> Case {
    let p = Program::parse(&format!("{HEAD}{fns}")).unwrap_or_else(|e| panic!("{e:?}"));
    let v = p.validate(yan_mir::Form::Backend);
    assert!(v.is_empty(), "{v:?}");
    Case {
        p,
        func: 0,
        fc: FuncCert::default(),
    }
}

impl Case {
    fn inv(mut self, b: u32, facts: &[&str]) -> Case {
        let facts = facts.iter().map(|t| t.parse().expect("a fact")).collect();
        self.fc.invariants.insert(b, facts);
        self
    }

    fn claim(mut self, block: u32, inst: u32, kind: SiteKind) -> Case {
        self.fc
            .sites
            .insert(SiteKey { block, inst, kind }, Vec::new());
        self
    }

    fn obls(&self) -> Vec<Obligation> {
        let claimed: BTreeSet<SiteKey> = self.fc.sites.keys().copied().collect();
        obligations(
            &self.p.funcs[self.func as usize],
            &self.fc.invariants,
            &claimed,
        )
        .unwrap_or_else(|e| panic!("{e:?}"))
    }

    fn obl(&self, at: At, goal: usize) -> Obligation {
        self.obls()
            .into_iter()
            .find(|o| o.at == at && o.goal == goal)
            .unwrap_or_else(|| panic!("no goal {goal} at {at:?}"))
    }

    /// Fill every derivation: `special` first, then [`brute`].
    fn proved_with(mut self, special: &dyn Fn(&Obligation) -> Option<Derivation>) -> Case {
        self.fc.edges.clear();
        for v in self.fc.sites.values_mut() {
            v.clear();
        }
        for o in self.obls() {
            let d = special(&o).or_else(|| brute(&o)).unwrap_or_else(|| {
                panic!("no proof of {:?} goal {}:\n{}", o.at, o.goal, listing(&o))
            });
            match o.at {
                At::Edge(k) => self.fc.edges.entry(k).or_default().push(d),
                At::Site(k) => self.fc.sites.entry(k).or_default().push(d),
            }
        }
        self
    }

    fn proved(self) -> Case {
        self.proved_with(&|_| None)
    }

    fn cert(&self) -> Certificate {
        let mut c = Certificate::default();
        c.funcs.insert(self.func, self.fc.clone());
        c
    }

    fn check(&self) -> Discharged<'_> {
        check(&self.p, &self.cert(), BuildMode::UncheckedProven)
    }

    /// The sites accepted, with no refusal.
    fn accepted(&self) -> Vec<(u32, u32, SiteKind)> {
        let t = self.check();
        assert_eq!(t.refusals(), &[], "\n{}", self.cert());
        t.sites().map(|s| (s.block, s.inst, s.kind)).collect()
    }

    /// The one refusal, with no site accepted.
    fn refused(&self) -> Reason {
        let t = self.check();
        assert_eq!(t.sites().count(), 0);
        match t.refusals() {
            [r] => {
                assert_eq!(r.func, self.func);
                r.reason.clone()
            }
            rs => panic!("expected one refusal, got {rs:?}"),
        }
    }
}

fn not_closed(r: Reason) -> At {
    match r {
        Reason::Rule {
            at,
            error: RuleError::NotClosed,
            ..
        } => at,
        r => panic!("expected a derivation that does not close, got {r:?}"),
    }
}

fn edge(b: u32, slot: u32) -> At {
    At::Edge(EdgeKey::Out(b, slot))
}

fn site(block: u32, inst: u32, kind: SiteKind) -> At {
    At::Site(SiteKey { block, inst, kind })
}

/// A loop over a list of two elements: `i < n` with `n = len(xs)` (D4 copy, comparison through a
/// copied bool, branch, `list_new`, `list_push`, `list_len`, `list_at`, `add_checked`).
const LOOP: &str = "fn 0 \"main\"() -> (unit) {
  local %0: ptr
  local %1: i64
  local %2: i64
  local %3: bool
  local %4: ptr
  local %5: i64
  local %6: bool
bb0:
  %0 = rt.list_new(8, 0)
  %4 = rt.list_push(%0, 8)
  %4 = rt.list_push(%0, 8)
  %2 = rt.list_len(%0)
  %1 = copy 0
  jump bb1
bb1:
  %3 = i64.lt %1, %2
  %6 = copy %3
  br %6, bb2, bb3
bb2:
  %4 = rt.list_at(%0, %1, 8)
  %5 = load %4[0]
  %1 = i64.add_checked %1, 1
  jump bb1
bb3:
  ret ()
}
";

const LOOP_INV: [&str; 2] = ["%1 >= 0", "len(%0) - %2 = 0"];
const BODY_INV: [&str; 3] = ["%1 >= 0", "len(%0) - %2 = 0", "%2 - %1 - 1 >= 0"];

fn looped(text: &str) -> Case {
    case(text)
        .inv(1, &LOOP_INV)
        .inv(2, &BODY_INV)
        .claim(2, 0, SiteKind::Bounds)
        .claim(2, 2, SiteKind::Overflow)
}

#[test]
fn a_loop_with_a_proven_index_is_discharged() {
    let c = looped(LOOP).proved();
    assert_eq!(
        c.accepted(),
        [(2, 0, SiteKind::Bounds), (2, 2, SiteKind::Overflow)]
    );
    let t = c.check();
    assert!(std::ptr::eq(t.program(), &c.p));
    assert!(t.discharges(&Site {
        func: 0,
        block: 2,
        inst: 0,
        kind: SiteKind::Bounds
    }));
    // The bounds goal `i < len` replays as `h(body) + h(len) + negation`.
    let o = c.obl(site(2, 0, SiteKind::Bounds), 1);
    assert_eq!(o.hyps.last().unwrap().to_string(), "%1 - len(%0) >= 0");
    let d = by(
        &o,
        &[
            (1, "%2 - %1 - 1 >= 0"),
            (1, "len(%0) - %2 = 0"),
            (1, "%1 - len(%0) >= 0"),
        ],
    );
    let mut c = c;
    c.fc.sites
        .get_mut(&SiteKey {
            block: 2,
            inst: 0,
            kind: SiteKind::Bounds,
        })
        .unwrap()[1] = d;
    assert_eq!(c.accepted().len(), 2);
}

#[test]
fn every_site_is_listed_and_the_text_form_round_trips_a_real_certificate() {
    let c = looped(LOOP).proved();
    let all: Vec<(u32, u32, SiteKind)> = sites(&c.p)
        .iter()
        .map(|s| (s.block, s.inst, s.kind))
        .collect();
    assert_eq!(all, [(2, 0, SiteKind::Bounds), (2, 2, SiteKind::Overflow)]);
    let text = c.cert().to_string();
    let back = Certificate::parse(&text).expect("parses");
    assert_eq!(back, c.cert());
    let t = check(&c.p, &back, BuildMode::UncheckedProven);
    assert_eq!(t.sites().count(), 2);
}

#[test]
fn checked_all_returns_an_empty_token_without_reading_the_certificate() {
    let c = looped(LOOP).proved();
    let mut cert = c.cert();
    cert.funcs.insert(99, FuncCert::default());
    let t = check(&c.p, &cert, BuildMode::CheckedAll);
    assert_eq!(t.sites().count(), 0);
    assert_eq!(t.refusals(), &[]);
    // The same certificate in `unchecked-proven` is read: fn 99 is refused, fn 0 accepted (D7).
    let t = check(&c.p, &cert, BuildMode::UncheckedProven);
    assert_eq!(t.sites().count(), 2);
    assert_eq!(
        t.refusals(),
        &[Refusal {
            func: 99,
            reason: Reason::NoFunction
        }]
    );
}

#[test]
fn an_invalid_program_is_refused() {
    let c = looped(LOOP).proved();
    let mut p = c.p.clone();
    p.funcs[0].blocks[0].insts.remove(4);
    p.funcs[0].blocks[0].lines.remove(4);
    let t = check(&p, &c.cert(), BuildMode::UncheckedProven);
    assert!(matches!(&t.refusals()[0].reason, Reason::InvalidProgram(m) if m.contains("I103")));
    assert_eq!(t.sites().count(), 0);
}

// D7, D11: forged and altered certificates of the loop.

#[test]
fn an_altered_coefficient_is_refused() {
    let mut c = looped(LOOP).proved();
    let d = &mut c
        .fc
        .sites
        .get_mut(&SiteKey {
            block: 2,
            inst: 0,
            kind: SiteKind::Bounds,
        })
        .unwrap()[1];
    let Step::Combine(parts) = &mut d.steps[0] else {
        panic!("a combination")
    };
    parts[0].0 += 1;
    assert_eq!(not_closed(c.refused()), site(2, 0, SiteKind::Bounds));
}

#[test]
fn a_dropped_hypothesis_is_refused() {
    // The bounds goal `i < len` without `i < n` in its combination.
    let mut c = looped(LOOP).proved();
    let key = SiteKey {
        block: 2,
        inst: 0,
        kind: SiteKind::Bounds,
    };
    let o = c.obl(At::Site(key), 1);
    c.fc.sites.get_mut(&key).unwrap()[1] =
        by(&o, &[(1, "len(%0) - %2 = 0"), (1, "%1 - len(%0) >= 0")]);
    assert_eq!(not_closed(c.refused()), At::Site(key));
    // Without `i < n` in the body's invariant the edge into the body has one goal fewer, and the
    // goals left do not prove the index.
    let mut c = looped(LOOP).proved();
    c.fc.invariants.get_mut(&2).unwrap().pop();
    let r = c.refused();
    assert!(
        matches!(
            r,
            Reason::GoalCount {
                want: 3,
                got: 4,
                ..
            }
        ),
        "{r:?}"
    );
    c.fc.edges.get_mut(&EdgeKey::Out(1, 0)).unwrap().pop();
    let r = c.refused();
    assert!(matches!(r, Reason::Rule { .. }), "{r:?}");
}

#[test]
fn an_invariant_on_the_wrong_block_is_refused() {
    let mut c = looped(LOOP).proved();
    let body = c.fc.invariants.remove(&2).unwrap();
    c.fc.invariants.insert(3, body);
    let r = c.refused();
    assert!(
        matches!(
            r,
            Reason::GoalCount { .. } | Reason::Rule { .. } | Reason::ExtraEdge(_)
        ),
        "{r:?}"
    );
}

#[test]
fn a_forged_invariant_is_refused() {
    // `i <= 1` is false at the loop head on the last iteration.
    let c = looped(LOOP).inv(1, &["%1 >= 0", "len(%0) - %2 = 0", "-%1 + 1 >= 0"]);
    let c = c.proved_with(&|o| (o.at == edge(2, 0) && o.goal == 3).then(|| close_on(vec![], 0)));
    assert_eq!(not_closed(c.refused()), edge(2, 0));
}

#[test]
fn missing_extra_and_miscounted_goals_are_refused() {
    let base = looped(LOOP).proved();
    let mut c = looped(LOOP).proved();
    c.fc.edges.remove(&EdgeKey::Out(2, 0));
    assert_eq!(
        c.refused(),
        Reason::GoalCount {
            at: edge(2, 0),
            want: 3,
            got: 0
        }
    );
    let mut c = looped(LOOP).proved();
    c.fc.edges.insert(
        EdgeKey::Out(1, 1),
        base.fc.edges[&EdgeKey::Out(0, 0)].clone(),
    );
    assert_eq!(c.refused(), Reason::ExtraEdge(EdgeKey::Out(1, 1)));
    let mut c = looped(LOOP).proved();
    c.fc.edges.insert(EdgeKey::Out(2, 7), Vec::new());
    assert_eq!(c.refused(), Reason::ExtraEdge(EdgeKey::Out(2, 7)));
    let mut c = looped(LOOP).proved();
    c.fc.sites
        .get_mut(&SiteKey {
            block: 2,
            inst: 2,
            kind: SiteKind::Overflow,
        })
        .unwrap()
        .pop();
    assert_eq!(
        c.refused(),
        Reason::GoalCount {
            at: site(2, 2, SiteKind::Overflow),
            want: 2,
            got: 1
        }
    );
}

#[test]
fn a_claim_that_is_not_a_site_is_refused() {
    for (b, i, k) in [
        (2, 1, SiteKind::Bounds),
        (2, 0, SiteKind::Overflow),
        (2, 2, SiteKind::DivZero),
        (9, 0, SiteKind::Bounds),
    ] {
        let mut c = looped(LOOP).proved();
        let key = SiteKey {
            block: b,
            inst: i,
            kind: k,
        };
        c.fc.sites.insert(key, Vec::new());
        assert_eq!(c.refused(), Reason::Vc(VcError::NoSite(key)));
    }
}

#[test]
fn an_invariant_over_a_pointer_or_a_fresh_value_is_refused() {
    for (fact, v) in [
        ("%0 >= 0", Var::Local(0)),
        ("len(%1) >= 0", Var::Len(1)),
        ("$0 >= 0", Var::Fresh(0)),
    ] {
        let c = looped(LOOP).inv(3, &[fact]);
        assert_eq!(c.refused(), Reason::Vc(VcError::BadVar(3, v)));
    }
    let c = looped(LOOP).inv(9, &["%1 >= 0"]);
    assert_eq!(c.refused(), Reason::Vc(VcError::NoBlock(9)));
}

#[test]
fn one_function_refused_keeps_the_other_accepted() {
    let two = format!(
        "{}\n{}",
        LOOP,
        LOOP.replace("fn 0 \"main\"", "fn 1 \"again\"")
    );
    let mut c = looped(&two).proved();
    let good = c.fc.clone();
    c.fc.invariants.get_mut(&2).unwrap().pop();
    let mut cert = Certificate::default();
    cert.funcs.insert(0, good);
    cert.funcs.insert(1, c.fc.clone());
    let t = check(&c.p, &cert, BuildMode::UncheckedProven);
    assert_eq!(t.sites().map(|s| s.func).collect::<Vec<_>>(), [0, 0]);
    assert_eq!(t.refusals().len(), 1);
    assert_eq!(t.refusals()[0].func, 1);
}

// D3: one accepted and one refused certificate per rule, at the check level.

/// `x * 2 == 1` never holds: the `then` block is unreachable, which only an integer argument
/// (rounding or a split) shows. `x` is a load, so nothing else is known of it.
const PARITY: &str = "fn 0 \"main\"() -> (unit) {
  local %0: i64
  local %1: i64
  local %2: bool
  local %3: ptr
bb0:
  %3 = rt.alloc(1)
  %0 = load %3[0]
  %1 = i64.mul_checked %0, 2
  %2 = i64.eq %1, 1
  br %2, bb1, bb2
bb1:
  ret ()
bb2:
  ret ()
}
";

fn parity() -> Case {
    case(PARITY).inv(1, &["-1 >= 0"])
}

fn parity_rounded(o: &Obligation) -> Derivation {
    let e = idx(o, "2*$0 - 1 = 0");
    let n = o.hyps.len();
    close_on(
        vec![
            Step::Round(e),
            Step::Combine(vec![(-1, e)]),
            Step::Round(n + 1),
            Step::Combine(vec![(1, n), (1, n + 2)]),
        ],
        n + 3,
    )
}

fn parity_split(o: &Obligation) -> Derivation {
    let e = idx(o, "2*$0 - 1 = 0");
    let n = o.hyps.len();
    Derivation {
        steps: vec![],
        end: End::Split {
            t: "$0".parse().unwrap(),
            c: 0,
            le: Box::new(close_on(vec![Step::Combine(vec![(2, n), (1, e)])], n + 1)),
            gt: Box::new(close_on(vec![Step::Combine(vec![(2, n), (-1, e)])], n + 1)),
        },
    }
}

#[test]
fn rounding_proves_the_parity_branch_unreachable() {
    let c = parity().proved_with(&|o| Some(parity_rounded(o)));
    assert_eq!(c.accepted(), []);
    // Without the rounding the real relaxation has the solution x = 1/2.
    let c = parity().proved_with(&|o| {
        let e = idx(o, "2*$0 - 1 = 0");
        let n = o.hyps.len();
        Some(close_on(
            vec![
                Step::Combine(vec![(-1, e)]),
                Step::Combine(vec![(1, e), (1, n)]),
            ],
            n + 1,
        ))
    });
    assert_eq!(not_closed(c.refused()), edge(0, 0));
    // Rounding a fact with no terms is no rule.
    let c = parity().proved_with(&|o| {
        let n = o.hyps.len();
        Some(close_on(vec![Step::Round(n - 1)], n))
    });
    assert!(matches!(
        c.refused(),
        Reason::Rule {
            error: RuleError::RoundNoTerms,
            ..
        }
    ));
}

#[test]
fn a_split_proves_it_too_and_needs_both_branches() {
    let c = parity().proved_with(&|o| Some(parity_split(o)));
    assert_eq!(c.accepted(), []);
    // A branch that does not close.
    let c = parity().proved_with(&|o| {
        let mut d = parity_split(o);
        if let End::Split { gt, .. } = &mut d.end {
            gt.end = End::Close(0);
        }
        Some(d)
    });
    assert_eq!(not_closed(c.refused()), edge(0, 0));
    // A branch that uses the other branch's fact (index n is the split fact in both).
    let c = parity().proved_with(&|o| {
        let mut d = parity_split(o);
        if let End::Split { gt, .. } = &mut d.end {
            gt.steps.clear();
            gt.end = End::Close(o.hyps.len() + 1);
        }
        Some(d)
    });
    assert!(matches!(
        c.refused(),
        Reason::Rule {
            error: RuleError::BadIndex(_),
            ..
        }
    ));
    // A split on a pointer local, and on a value the walk never made.
    for t in ["len(%0)", "$9"] {
        let c = parity().proved_with(&|o| {
            let mut d = parity_split(o);
            if let End::Split { t: s, .. } = &mut d.end {
                *s = t.parse().unwrap();
            }
            Some(d)
        });
        assert!(
            matches!(
                c.refused(),
                Reason::Rule {
                    error: RuleError::UnknownVar(_),
                    ..
                }
            ),
            "{t}"
        );
    }
    // The text form refuses a split with one branch.
    let c = parity().proved_with(&|o| Some(parity_split(o)));
    let text = c.cert().to_string();
    let one = text.replacen("      } else {\n", "      }\n", 1);
    assert!(Certificate::parse(&one).is_err());
}

#[test]
fn combine_refuses_a_negative_inequality_coefficient_and_a_bad_index() {
    let mut c = looped(LOOP).proved();
    let key = SiteKey {
        block: 2,
        inst: 0,
        kind: SiteKind::Bounds,
    };
    let o = c.obl(At::Site(key), 0);
    let ge0 = idx(&o, "%1 >= 0");
    let neg = o.hyps.len() - 1;
    // `-1 * (i >= 0)` is not a consequence; `+1` is.
    c.fc.sites.get_mut(&key).unwrap()[0] =
        close_on(vec![Step::Combine(vec![(-1, ge0), (-1, neg)])], neg + 1);
    assert!(matches!(
        c.refused(),
        Reason::Rule {
            error: RuleError::NegativeOnInequality,
            ..
        }
    ));
    c.fc.sites.get_mut(&key).unwrap()[0] =
        close_on(vec![Step::Combine(vec![(1, ge0), (1, neg + 1)])], neg + 1);
    assert!(matches!(
        c.refused(),
        Reason::Rule {
            error: RuleError::BadIndex(_),
            ..
        }
    ));
    c.fc.sites.get_mut(&key).unwrap()[0] =
        close_on(vec![Step::Combine(vec![(1, ge0), (0, neg)])], neg + 1);
    assert!(matches!(
        c.refused(),
        Reason::Rule {
            error: RuleError::ZeroCoefficient,
            ..
        }
    ));
}

#[test]
fn close_refuses_a_fact_that_is_not_false() {
    let mut c = looped(LOOP).proved();
    let key = SiteKey {
        block: 2,
        inst: 0,
        kind: SiteKind::Bounds,
    };
    c.fc.sites.get_mut(&key).unwrap()[0] = close_on(vec![], 0);
    assert_eq!(not_closed(c.refused()), At::Site(key));
}

#[test]
fn i128_overflow_refuses_the_derivation() {
    let mut c = looped(LOOP).proved();
    let key = SiteKey {
        block: 2,
        inst: 0,
        kind: SiteKind::Bounds,
    };
    let o = c.obl(At::Site(key), 0);
    // A range hypothesis has a constant near 2^63; 2^65 times it leaves i128.
    let r = idx(&o, "%1 + 9223372036854775808 >= 0");
    c.fc.sites.get_mut(&key).unwrap()[0] =
        close_on(vec![Step::Combine(vec![(1 << 65, r)])], o.hyps.len());
    assert!(matches!(
        c.refused(),
        Reason::Rule {
            error: RuleError::Overflow,
            ..
        }
    ));
}

// D4: one accepted and one refused certificate per modelled instruction, and for each rule that
// makes values or lengths unknown.

fn main_fn(locals: &str, body: &str) -> String {
    format!("fn 0 \"main\"() -> (unit) {{\n{locals}bb0:\n{body}  jump bb1\nbb1:\n  ret ()\n}}\n")
}

/// The certificate that proves `facts` at bb1's entry: accepted when they hold, refused when one is
/// changed by one.
fn holds_at_exit(locals: &str, body: &str, facts: &[&str]) -> Case {
    case(&main_fn(locals, body)).inv(1, facts).proved()
}

fn fails_at_exit(locals: &str, body: &str, facts: &[&str]) -> Reason {
    let c = case(&main_fn(locals, body)).inv(1, facts);
    // The forged certificate closes each goal on its last hypothesis, which is not false.
    let c = c.proved_with(&|o| Some(close_on(vec![], o.hyps.len() - 1)));
    c.refused()
}

const INTS: &str = "  local %0: i64\n  local %1: i64\n  local %2: i64\n  local %3: ptr\n  local %4: ptr\n  local %5: ptr\n  local %6: bool\n";

#[test]
fn copy_is_exact() {
    let body = "  %0 = copy 5\n  %1 = copy %0\n";
    holds_at_exit(INTS, body, &["%1 - 5 = 0"]).accepted();
    not_closed(fails_at_exit(INTS, body, &["%1 - 6 = 0"]));
    // A copy from another type is unknown.
    let locals = format!("{INTS}  local %7: i8\n");
    let body = "  %7 = copy 5\n  %0 = copy %7\n";
    not_closed(fails_at_exit(&locals, body, &["%0 - 5 = 0"]));
}

#[test]
fn add_and_sub_checked_are_exact_and_give_their_range() {
    let body = "  %0 = copy 5\n  %1 = i64.add_checked %0, 3\n  %2 = i64.sub_checked %1, 10\n";
    holds_at_exit(INTS, body, &["%1 - 8 = 0", "%2 + 2 = 0"]).accepted();
    not_closed(fails_at_exit(INTS, body, &["%2 + 3 = 0"]));
    // The overflow site of `x + 1` for an unknown `x` cannot be discharged; `x - (-1)` after it
    // can, from the range the first operation leaves.
    let body = "  %3 = rt.alloc(1)\n  %0 = load %3[0]\n  %1 = i64.add_checked %0, 1\n  %2 = i64.sub_checked %0, -1\n";
    let c = case(&main_fn(INTS, body))
        .claim(0, 3, SiteKind::Overflow)
        .proved();
    assert_eq!(c.accepted(), [(0, 3, SiteKind::Overflow)]);
    let c = case(&main_fn(INTS, body))
        .claim(0, 2, SiteKind::Overflow)
        .proved_with(&|o| Some(close_on(vec![], o.hyps.len() - 1)));
    not_closed(c.refused());
}

#[test]
fn mul_checked_is_exact_by_a_constant_only() {
    let body = "  %0 = copy 7\n  %1 = i64.mul_checked %0, 3\n  %2 = i64.mul_checked 2, %1\n";
    holds_at_exit(INTS, body, &["%2 - 42 = 0"]).accepted();
    not_closed(fails_at_exit(INTS, body, &["%2 - 43 = 0"]));
    // A product of two unknowns is unknown, and its site cannot be claimed.
    let body = "  %3 = rt.alloc(1)\n  %0 = load %3[0]\n  %1 = i64.mul_checked %0, %0\n";
    not_closed(fails_at_exit(INTS, body, &["%1 >= 0"]));
    let c = case(&main_fn(INTS, body)).claim(0, 2, SiteKind::Overflow);
    assert_eq!(
        c.refused(),
        Reason::Vc(VcError::NoSite(SiteKey {
            block: 0,
            inst: 2,
            kind: SiteKind::Overflow
        }))
    );
}

/// `xs` of length 8 indexed by `x mod 8`, and `x floor_div 8`.
fn div_body(n: usize, divisor: &str) -> String {
    let mut b = String::from("  %3 = rt.alloc(1)\n  %0 = load %3[0]\n  %4 = rt.list_new(8, 0)\n");
    for _ in 0..n {
        b.push_str("  %5 = rt.list_push(%4, 8)\n");
    }
    b.push_str(&format!(
        "  %1 = i64.mod %0, {divisor}\n  %2 = i64.floor_div %0, {divisor}\n  %5 = rt.list_at(%4, %1, 8)\n"
    ));
    b
}

#[test]
fn floor_div_and_mod_by_a_positive_constant_are_exact() {
    let at = |n: usize| 3 + n as u32;
    let body = div_body(8, "8");
    let c = case(&main_fn(INTS, &body))
        .claim(0, at(8), SiteKind::DivZero)
        .claim(0, at(8) + 1, SiteKind::DivZero)
        .claim(0, at(8) + 1, SiteKind::DivOverflow)
        .claim(0, at(8) + 2, SiteKind::Bounds)
        .inv(1, &["-%1 + 7 >= 0", "%0 - 8*%2 >= 0"])
        .proved();
    assert_eq!(c.accepted().len(), 4);
    // `mod` has no overflow guard to discharge.
    let key = SiteKey {
        block: 0,
        inst: at(8),
        kind: SiteKind::DivOverflow,
    };
    let c = case(&main_fn(INTS, &body)).claim(0, at(8), SiteKind::DivOverflow);
    assert_eq!(c.refused(), Reason::Vc(VcError::NoSite(key)));
    // Seven elements: `x mod 8` may be 7.
    let body = div_body(7, "8");
    let c = case(&main_fn(INTS, &body))
        .claim(0, at(7) + 2, SiteKind::Bounds)
        .proved_with(&|o| (o.goal == 1).then(|| close_on(vec![], o.hyps.len() - 1)));
    not_closed(c.refused());
    // By an unknown divisor nothing is known, not even that it is nonzero.
    let body = "  %3 = rt.alloc(1)\n  %0 = load %3[0]\n  %2 = load %3[1]\n  %1 = i64.mod %0, %2\n";
    let c = case(&main_fn(INTS, body))
        .claim(0, 3, SiteKind::DivZero)
        .proved_with(&|o| Some(close_on(vec![], o.hyps.len() - 1)));
    not_closed(c.refused());
}

/// A comparison of one block, tested by its branch: `then` gets `x < 10`.
fn branchy(between: &str, cmp: &str) -> String {
    format!(
        "fn 0 \"main\"() -> (unit) {{
{INTS}bb0:
  %3 = rt.alloc(1)
  %0 = load %3[0]
  %6 = i64.{cmp} %0, 10
{between}  br %6, bb1, bb2
bb1:
  ret ()
bb2:
  ret ()
}}
"
    )
}

#[test]
fn a_comparison_gives_its_branch_a_fact() {
    // (comparison, then fact, a false one, else fact, a false one)
    for (cmp, then, els) in [
        (
            "lt",
            Some(("-%0 + 9 >= 0", "-%0 + 8 >= 0")),
            Some(("%0 - 10 >= 0", "%0 - 11 >= 0")),
        ),
        (
            "le",
            Some(("-%0 + 10 >= 0", "-%0 + 9 >= 0")),
            Some(("%0 - 11 >= 0", "%0 - 12 >= 0")),
        ),
        (
            "gt",
            Some(("%0 - 11 >= 0", "%0 - 12 >= 0")),
            Some(("-%0 + 10 >= 0", "-%0 + 9 >= 0")),
        ),
        (
            "ge",
            Some(("%0 - 10 >= 0", "%0 - 11 >= 0")),
            Some(("-%0 + 9 >= 0", "-%0 + 8 >= 0")),
        ),
        ("eq", Some(("%0 - 10 = 0", "%0 - 11 = 0")), None),
        ("ne", None, Some(("%0 - 10 = 0", "%0 - 11 = 0"))),
    ] {
        let build = |good: bool| {
            let mut c = case(&branchy("", cmp));
            if let Some((t, bad)) = then {
                c = c.inv(1, &[if good { t } else { bad }]);
            }
            if let Some((e, bad)) = els {
                c = c.inv(2, &[if good { e } else { bad }]);
            }
            c
        };
        build(true).proved().accepted();
        let c = build(false).proved_with(&|o| Some(close_on(vec![], o.hyps.len() - 1)));
        not_closed(c.refused());
    }
}

#[test]
fn a_comparison_whose_operand_is_assigned_before_the_branch_gives_nothing() {
    let c = case(&branchy("  %0 = copy %0\n", "lt")).inv(1, &["-%0 + 9 >= 0"]);
    let c = c.proved_with(&|o| Some(close_on(vec![], o.hyps.len() - 1)));
    not_closed(c.refused());
    // Nor does a comparison of another block.
    let text = format!(
        "fn 0 \"main\"() -> (unit) {{\n{INTS}bb0:\n  %3 = rt.alloc(1)\n  %0 = load %3[0]\n  %6 = i64.lt %0, 10\n  jump bb1\nbb1:\n  br %6, bb2, bb3\nbb2:\n  ret ()\nbb3:\n  ret ()\n}}\n"
    );
    let c = case(&text).inv(2, &["-%0 + 9 >= 0"]);
    let c = c.proved_with(&|o| Some(close_on(vec![], o.hyps.len() - 1)));
    assert!(matches!(c.refused(), Reason::Rule { .. }));
}

#[test]
fn switch_gives_each_target_its_index_and_otherwise_nothing() {
    let text = format!(
        "fn 0 \"main\"() -> (unit) {{
{INTS}bb0:
  %3 = rt.alloc(1)
  %0 = load %3[0]
  switch %0 [bb1, bb2] else bb3
bb1:
  ret ()
bb2:
  ret ()
bb3:
  ret ()
}}
"
    );
    case(&text)
        .inv(1, &["%0 = 0"])
        .inv(2, &["%0 - 1 = 0"])
        .proved()
        .accepted();
    let c = case(&text)
        .inv(3, &["%0 - 2 >= 0"])
        .proved_with(&|o| Some(close_on(vec![], o.hyps.len() - 1)));
    not_closed(c.refused());
}

#[test]
fn list_new_len_and_push_are_exact() {
    let body = "  %3 = rt.list_new(8, 0)\n  %5 = rt.list_push(%3, 8)\n  %0 = rt.list_len(%3)\n  %4 = copy %3\n  %5 = rt.list_push(%4, 8)\n";
    holds_at_exit(INTS, body, &["%0 - 1 = 0", "len(%3) - 2 = 0"]).accepted();
    not_closed(fails_at_exit(INTS, body, &["len(%3) - 1 = 0"]));
    // A push makes every other list's length unknown: `%4` may be the same list as `%3`.
    let body = "  %3 = rt.list_new(8, 0)\n  %4 = rt.list_new(8, 0)\n  %5 = rt.list_push(%4, 8)\n";
    holds_at_exit(INTS, body, &["len(%4) - 1 = 0"]).accepted();
    not_closed(fails_at_exit(INTS, body, &["len(%3) = 0"]));
}

#[test]
fn a_push_lengthens_only_a_list_known_to_have_slots() {
    // A list of elements of no slots keeps no words: its length stays 0 after a push.
    let body = "  %3 = rt.list_new(0, 0)\n  %5 = rt.list_push(%3, 0)\n  %0 = rt.list_len(%3)\n";
    not_closed(fails_at_exit(INTS, body, &["%0 - 1 = 0"]));
    holds_at_exit(INTS, body, &["%0 >= 0"]).accepted();
    // Nor is its `list_at` a site: it is always the runtime call.
    let body = "  %3 = rt.list_new(0, 0)\n  %5 = rt.list_at(%3, 0, 0)\n";
    let key = SiteKey {
        block: 0,
        inst: 1,
        kind: SiteKind::Bounds,
    };
    let c = case(&main_fn(INTS, body)).claim(0, 1, SiteKind::Bounds);
    assert_eq!(c.refused(), Reason::Vc(VcError::NoSite(key)));
    // A list from a parameter: its slot count is known only after a `list_at` of slots.
    let f = |between: &str| {
        format!(
            "fn 0 \"main\"() -> (unit) {{\nbb0:\n  ret ()\n}}\n\nfn 1 \"f\"(ptr) -> () {{\n  local %1: i64\n  local %2: i64\n  local %3: ptr\nbb0:\n  %1 = rt.list_len(%0)\n{between}  %3 = rt.list_push(%0, 8)\n  %2 = rt.list_len(%0)\n  jump bb1\nbb1:\n  ret\n}}\n"
        )
    };
    let mut c = case(&f("  %3 = rt.list_at(%0, 0, 8)\n")).inv(1, &["%2 - %1 - 1 = 0"]);
    c.func = 1;
    c.proved().accepted();
    let mut c = case(&f("")).inv(1, &["%2 - %1 - 1 = 0"]);
    c.func = 1;
    let c = c.proved_with(&|o| Some(close_on(vec![], o.hyps.len() - 1)));
    not_closed(c.refused());
}

#[test]
fn list_at_gives_its_index_range_after_the_site() {
    // `%0` unknown, `%1 = len`: after the access `0 <= x < len <= max`, so `x + 1` cannot overflow.
    let body = "  %4 = rt.list_new(8, 0)\n  %3 = rt.alloc(1)\n  %0 = load %3[0]\n  %1 = rt.list_len(%4)\n  %5 = rt.list_at(%4, %0, 8)\n  %2 = i64.add_checked %0, 1\n";
    let c = case(&main_fn(INTS, body))
        .claim(0, 5, SiteKind::Overflow)
        .proved_with(&|o| {
            (o.goal == 1).then(|| {
                by(
                    o,
                    &[
                        (1, "$0 - 9223372036854775807 >= 0"),
                        (1, "-$0 + $1 - 1 >= 0"),
                        (1, "-$2 + 9223372036854775807 >= 0"),
                        (1, "-$1 + $2 = 0"),
                    ],
                )
            })
        });
    assert_eq!(c.accepted(), [(0, 5, SiteKind::Overflow)]);
    // Before the access the range is not known.
    let before = body.replace(
        "  %5 = rt.list_at(%4, %0, 8)\n  %2 = i64.add_checked %0, 1\n",
        "  %2 = i64.add_checked %0, 1\n  %5 = rt.list_at(%4, %0, 8)\n",
    );
    let c = case(&main_fn(INTS, &before))
        .claim(0, 4, SiteKind::Overflow)
        .proved_with(&|o| Some(close_on(vec![], o.hyps.len() - 1)));
    not_closed(c.refused());
}

#[test]
fn a_load_gives_an_unknown_value() {
    let body = "  %3 = rt.alloc(1)\n  %0 = copy 5\n  store %3[0], %0\n  %1 = load %3[0]\n";
    not_closed(fails_at_exit(INTS, body, &["%1 - 5 = 0"]));
    holds_at_exit(INTS, body, &["%0 - 5 = 0"]).accepted();
}

#[test]
fn a_call_or_an_unmodelled_runtime_call_makes_lengths_unknown() {
    let callee = "\nfn 1 \"f\"() -> () {\nbb0:\n  ret\n}\n";
    for (between, survives) in [
        ("", true),
        ("  %3 = rt.list_data(%4)\n", true),
        ("  call fn1()\n", false),
        ("  rt.list_reverse(%4)\n", false),
        (
            "  %3 = copy %4\n  %0 = atomic.load.i64 seq_cst seq_cst %3\n",
            false,
        ),
    ] {
        let locals = INTS.replace(
            "  local %3: ptr",
            if between.contains("list_data") {
                "  local %3: i64"
            } else {
                "  local %3: ptr"
            },
        );
        let body = format!("  %4 = rt.list_new(8, 0)\n{between}");
        let text = format!("{}{callee}", main_fn(&locals, &body));
        if survives {
            case(&text).inv(1, &["len(%4) = 0"]).proved().accepted();
        } else {
            let c = case(&text)
                .inv(1, &["len(%4) = 0"])
                .proved_with(&|o| Some(close_on(vec![], o.hyps.len() - 1)));
            not_closed(c.refused());
        }
    }
}

#[test]
fn a_store_keeps_lengths_only_through_an_element_slot() {
    // `%5` is defined only by `list_at`: its slots hold no length.
    let elem = "  %4 = rt.list_new(8, 0)\n  %5 = rt.list_push(%4, 8)\n  %3 = rt.list_at(%4, 0, 8)\n  store %3[0], 1\n";
    let c = case(&main_fn(INTS, elem))
        .inv(1, &["len(%4) - 1 = 0"])
        .proved();
    c.accepted();
    // Through the pointer `list_push` returned, which D4 does not count as an element slot.
    let block = "  %4 = rt.list_new(8, 0)\n  %5 = rt.list_push(%4, 8)\n  store %5[0], 1\n";
    not_closed(fails_at_exit(INTS, block, &["len(%4) - 1 = 0"]));
}

#[test]
fn a_raw_store_leaves_the_function_without_a_certificate() {
    let locals = format!("{INTS}  local %7: i64\n  local %8: i64\n  pin %7\n");
    for (body, at) in [
        ("  %7 = copy 1\n  %8 = addr %7\n  store %8[0], 2\n", 2),
        (
            "  %7 = copy 1\n  %8 = addr %7\n  atomic.store.i64 seq_cst seq_cst %8, 2\n",
            2,
        ),
        (
            "  %4 = rt.list_new(8, 0)\n  %8 = rt.list_data(%4)\n  %8 = i64.add_checked %8, 8\n  store %8[0], 2\n",
            3,
        ),
    ] {
        let c = case(&main_fn(&locals, body));
        assert_eq!(
            c.refused(),
            Reason::Vc(VcError::RawStore { block: 0, inst: at }),
            "{body}"
        );
    }
    // A store to the slot `list_data` gives, unchanged, is an element store.
    let body = "  %4 = rt.list_new(8, 0)\n  %5 = rt.list_push(%4, 8)\n  %8 = rt.list_data(%4)\n  store %8[0], 2\n";
    case(&main_fn(&locals, body))
        .inv(1, &["len(%4) - 1 = 0"])
        .proved()
        .accepted();
}

#[test]
fn pinned_locals_become_unknown_at_every_call_and_store() {
    let locals = format!("{INTS}  local %7: i64\n  pin %7\n");
    let body = "  %7 = copy 5\n";
    let c = case(&main_fn(&locals, body))
        .inv(1, &["%7 - 5 = 0"])
        .proved();
    c.accepted();
    let call = "\nfn 1 \"f\"() -> () {\nbb0:\n  ret\n}\n";
    for (before, after) in [
        ("", "  call fn1()\n"),
        ("", "  %3 = rt.list_new(8, 0)\n"),
        (
            "  %3 = rt.list_new(8, 0)\n  %5 = rt.list_push(%3, 8)\n",
            "  store %5[0], 1\n",
        ),
    ] {
        let body = format!("{before}  %7 = copy 5\n{after}");
        let c = case(&format!("{}{call}", main_fn(&locals, &body))).inv(1, &["%7 - 5 = 0"]);
        let c = c.proved_with(&|o| Some(close_on(vec![], o.hyps.len() - 1)));
        not_closed(c.refused());
    }
}

#[test]
fn the_lowered_form_has_no_conditions() {
    let text =
        format!("{HEAD}fn 0 \"main\"() -> (unit) {{\nbb0:\n  suspend bb1\nbb1:\n  ret ()\n}}\n");
    let p = Program::parse(&text).expect("parses");
    assert_eq!(
        obligations(&p.funcs[0], &Default::default(), &Default::default()),
        Err(VcError::NotBackend(0))
    );
    let mut cert = Certificate::default();
    cert.funcs.insert(0, FuncCert::default());
    let t = check(&p, &cert, BuildMode::UncheckedProven);
    assert!(matches!(&t.refusals()[0].reason, Reason::InvalidProgram(m) if m.contains("I106")));
}

#[test]
fn the_entry_edge_knows_only_the_types() {
    let text = "fn 0 \"main\"() -> (unit) {\nbb0:\n  ret ()\n}\n\nfn 1 \"f\"(u8) -> (unit) {\nbb0:\n  ret ()\n}\n";
    let mut c = case(text).inv(0, &["-%0 + 255 >= 0"]);
    c.func = 1;
    c.proved().accepted();
    let mut c = case(text).inv(0, &["-%0 + 254 >= 0"]);
    c.func = 1;
    let c = c.proved_with(&|o| Some(close_on(vec![], o.hyps.len() - 1)));
    not_closed(c.refused());
}

/// Random single-character changes to a valid certificate's text never panic the parser or the
/// checker, and whatever the checker accepts is a site the certificate claimed.
#[test]
fn mutated_certificates_never_panic() {
    let c = looped(LOOP).proved();
    let text = c.cert().to_string();
    let bytes = text.as_bytes();
    let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = move |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % n as u64) as usize
    };
    let mut accepted = 0;
    for _ in 0..2000 {
        let mut b = bytes.to_vec();
        let at = next(b.len());
        b[at] = b"0123456789-h% "[next(14)];
        let Ok(t) = std::str::from_utf8(&b) else {
            continue;
        };
        let Ok(cert) = Certificate::parse(t) else {
            continue;
        };
        let tok = check(&c.p, &cert, BuildMode::UncheckedProven);
        for s in tok.sites() {
            assert!(cert.funcs[&s.func].sites.contains_key(&SiteKey {
                block: s.block,
                inst: s.inst,
                kind: s.kind
            }));
        }
        accepted += usize::from(tok.refusals().is_empty());
    }
    assert!(
        accepted > 0,
        "the unmutated positions keep some certificates whole"
    );
}
