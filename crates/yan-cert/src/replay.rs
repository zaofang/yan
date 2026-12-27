//! Replay of a derivation against a goal's hypotheses (RFC 0203 D3). Replay checks each step and
//! never searches: a derivation either closes in every branch or is refused.

use crate::cert::{Derivation, End, Step};
use crate::linear::{Constraint, LinExpr, Var};

/// The deepest nesting of splits a derivation may have, so that a forged certificate cannot
/// exhaust the stack. The parser enforces the same limit.
pub const MAX_SPLIT_DEPTH: usize = 256;

/// Why a derivation was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuleError {
    /// A step names a fact that does not exist (yet, or in this branch).
    BadIndex(usize),
    /// Combine: a coefficient of zero.
    ZeroCoefficient,
    /// Combine: a negative coefficient on an inequality.
    NegativeOnInequality,
    /// Combine: no facts, or one fact named twice.
    BadCombination,
    /// Round: the fact has no terms.
    RoundNoTerms,
    /// Close: the fact has terms, or its constant does not make it false.
    NotClosed,
    /// Split: `t` has no terms or has a constant.
    BadSplit,
    /// Split: `t` names a variable the goal does not have.
    UnknownVar(Var),
    /// Splits nest deeper than [`MAX_SPLIT_DEPTH`].
    TooDeep,
    /// Exact arithmetic left `i128`.
    Overflow,
}

/// Whether `d` refutes `hyps`. `known` says which variables a split may name.
pub(crate) fn refute(
    hyps: &mut Vec<Constraint>,
    d: &Derivation,
    known: &dyn Fn(Var) -> bool,
) -> Result<(), RuleError> {
    replay(hyps, d, known, 0)
}

fn replay(
    hyps: &mut Vec<Constraint>,
    d: &Derivation,
    known: &dyn Fn(Var) -> bool,
    depth: usize,
) -> Result<(), RuleError> {
    if depth > MAX_SPLIT_DEPTH {
        return Err(RuleError::TooDeep);
    }
    let base = hyps.len();
    let out = (|| {
        for s in &d.steps {
            let fact = match s {
                Step::Combine(parts) => combine(hyps, parts)?,
                Step::Round(i) => {
                    let h = get(hyps, *i)?;
                    if h.expr.terms().is_empty() {
                        return Err(RuleError::RoundNoTerms);
                    }
                    Constraint::ge(h.expr.rounded().ok_or(RuleError::Overflow)?)
                }
            };
            hyps.push(fact);
        }
        match &d.end {
            End::Close(i) if get(hyps, *i)?.is_contradiction() => Ok(()),
            End::Close(_) => Err(RuleError::NotClosed),
            End::Split { t, c, le, gt } => {
                if t.terms().is_empty() || t.constant_term() != 0 {
                    return Err(RuleError::BadSplit);
                }
                if let Some(v) = t.vars().find(|v| !known(*v)) {
                    return Err(RuleError::UnknownVar(v));
                }
                let o = RuleError::Overflow;
                let below = t.scale(-1).and_then(|e| e.plus(*c)).ok_or(o)?;
                let above = c
                    .checked_add(1)
                    .and_then(|c1| t.plus(c1.checked_neg()?))
                    .ok_or(o)?;
                let at = hyps.len();
                hyps.push(Constraint::ge(below));
                replay(hyps, le, known, depth + 1)?;
                hyps.truncate(at);
                hyps.push(Constraint::ge(above));
                replay(hyps, gt, known, depth + 1)
            }
        }
    })();
    hyps.truncate(base);
    out
}

fn get(hyps: &[Constraint], i: usize) -> Result<&Constraint, RuleError> {
    hyps.get(i).ok_or(RuleError::BadIndex(i))
}

fn combine(hyps: &[Constraint], parts: &[(i128, usize)]) -> Result<Constraint, RuleError> {
    if parts.is_empty() {
        return Err(RuleError::BadCombination);
    }
    let mut sum = LinExpr::constant(0);
    let mut eq = true;
    for (n, (k, i)) in parts.iter().enumerate() {
        if parts[..n].iter().any(|(_, j)| j == i) {
            return Err(RuleError::BadCombination);
        }
        let h = get(hyps, *i)?;
        if *k == 0 {
            return Err(RuleError::ZeroCoefficient);
        }
        if !h.eq && *k < 0 {
            return Err(RuleError::NegativeOnInequality);
        }
        eq &= h.eq;
        sum = sum.add_scaled(&h.expr, *k).ok_or(RuleError::Overflow)?;
    }
    Ok(Constraint { expr: sum, eq })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(text: &str) -> Constraint {
        text.parse().expect("a constraint")
    }

    fn close(steps: Vec<Step>, at: usize) -> Derivation {
        Derivation {
            steps,
            end: End::Close(at),
        }
    }

    fn run(hyps: &[&str], d: &Derivation) -> Result<(), RuleError> {
        let mut h: Vec<Constraint> = hyps.iter().map(|t| c(t)).collect();
        let r = refute(&mut h, d, &|_| true);
        assert_eq!(
            h.len(),
            hyps.len(),
            "replay leaves the hypotheses as it found them"
        );
        r
    }

    #[test]
    fn combine_round_split_and_close() {
        // x >= 0 and -x - 1 >= 0.
        let d = close(vec![Step::Combine(vec![(1, 0), (1, 1)])], 2);
        assert_eq!(run(&["%0 >= 0", "-%0 - 1 >= 0"], &d), Ok(()));
        // 2y = 1 has no integer solution: round both sides.
        let d = close(
            vec![
                Step::Round(0),
                Step::Combine(vec![(-1, 0)]),
                Step::Round(2),
                Step::Combine(vec![(1, 1), (1, 3)]),
            ],
            4,
        );
        assert_eq!(run(&["2*%0 - 1 = 0"], &d), Ok(()));
        // The same by a split on y <= 0.
        let d = Derivation {
            steps: vec![],
            end: End::Split {
                t: LinExpr::var(Var::Local(0)),
                c: 0,
                le: Box::new(close(vec![Step::Combine(vec![(2, 1), (1, 0)])], 2)),
                gt: Box::new(close(vec![Step::Combine(vec![(2, 1), (-1, 0)])], 2)),
            },
        };
        assert_eq!(run(&["2*%0 - 1 = 0"], &d), Ok(()));
    }

    #[test]
    fn each_rule_refuses_its_misuse() {
        let h = ["%0 >= 0", "-%0 - 1 >= 0"];
        let comb = |parts| close(vec![Step::Combine(parts)], 2);
        assert_eq!(
            run(&h, &comb(vec![(1, 0), (2, 1)])),
            Err(RuleError::NotClosed)
        );
        assert_eq!(
            run(&h, &comb(vec![(-1, 0), (1, 1)])),
            Err(RuleError::NegativeOnInequality)
        );
        assert_eq!(
            run(&h, &comb(vec![(0, 0), (1, 1)])),
            Err(RuleError::ZeroCoefficient)
        );
        assert_eq!(
            run(&h, &comb(vec![(1, 0), (1, 0)])),
            Err(RuleError::BadCombination)
        );
        assert_eq!(run(&h, &comb(vec![])), Err(RuleError::BadCombination));
        assert_eq!(
            run(&h, &comb(vec![(1, 0), (1, 2)])),
            Err(RuleError::BadIndex(2))
        );
        assert_eq!(run(&h, &close(vec![], 0)), Err(RuleError::NotClosed));
        assert_eq!(
            run(&["0 >= 0"], &close(vec![], 0)),
            Err(RuleError::NotClosed)
        );
        assert_eq!(
            run(&["3 >= 0"], &close(vec![Step::Round(0)], 1)),
            Err(RuleError::RoundNoTerms)
        );
        let big = format!("{}*%0 >= 0", i128::MAX);
        assert_eq!(run(&[&big], &comb(vec![(2, 0)])), Err(RuleError::Overflow));
    }

    #[test]
    fn a_split_needs_both_branches_to_close_and_scopes_its_facts() {
        let le_closes = close(vec![Step::Combine(vec![(2, 1), (1, 0)])], 2);
        let split = |gt: Derivation| Derivation {
            steps: vec![],
            end: End::Split {
                t: LinExpr::var(Var::Local(0)),
                c: 0,
                le: Box::new(le_closes.clone()),
                gt: Box::new(gt),
            },
        };
        // The far branch reuses the near branch's derived fact, which it does not have.
        let d = split(close(vec![], 2));
        assert_eq!(run(&["2*%0 - 1 = 0"], &d), Err(RuleError::BadIndex(2)));
        let d = split(close(vec![], 1));
        assert_eq!(run(&["2*%0 - 1 = 0"], &d), Err(RuleError::NotClosed));
        let d = split(close(vec![], 3));
        assert_eq!(run(&["2*%0 - 1 = 0"], &d), Err(RuleError::BadIndex(3)));
        let mut bad = split(close(vec![], 0));
        if let End::Split { t, .. } = &mut bad.end {
            *t = LinExpr::new([(Var::Local(0), 1)], 1).unwrap();
        }
        assert_eq!(run(&["2*%0 - 1 = 0"], &bad), Err(RuleError::BadSplit));
        let mut h = vec![c("2*%0 - 1 = 0")];
        assert_eq!(
            refute(&mut h, &split(close(vec![], 0)), &|v| v != Var::Local(0)),
            Err(RuleError::UnknownVar(Var::Local(0)))
        );
    }

    #[test]
    fn nesting_is_bounded() {
        let leaf = close(vec![Step::Combine(vec![(1, 0), (1, 1)])], 2);
        let mut d = leaf.clone();
        for _ in 0..=MAX_SPLIT_DEPTH {
            d = Derivation {
                steps: vec![],
                end: End::Split {
                    t: LinExpr::var(Var::Local(1)),
                    c: 0,
                    le: Box::new(d),
                    gt: Box::new(leaf.clone()),
                },
            };
        }
        assert_eq!(
            run(&["%0 >= 0", "-%0 - 1 >= 0"], &d),
            Err(RuleError::TooDeep)
        );
    }
}
