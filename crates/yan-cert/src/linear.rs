//! Linear facts over integer variables, in exact `i128` arithmetic. Every operation is checked: an
//! overflow is `None`, which the checker turns into a refusal (RFC 0203 D3).

use std::fmt::{self, Display, Formatter};

use yan_mir::Local;

/// An integer variable of a verification condition.
///
/// The order of the variants is the canonical order of terms and of the range hypotheses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Var {
    /// `%n`: the value of integer local `n` at the entry of the block the condition starts in.
    Local(Local),
    /// `len(%n)`: the length of the list that pointer local `n` holds at that entry.
    Len(Local),
    /// `$k`: the `k`-th value the walk over the block's instructions introduced (an unknown
    /// result, a quotient or remainder, a length made unknown), counted from 0.
    Fresh(u32),
}

impl Display for Var {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Var::Local(n) => write!(f, "%{n}"),
            Var::Len(n) => write!(f, "len(%{n})"),
            Var::Fresh(k) => write!(f, "${k}"),
        }
    }
}

/// `sum(c * v) + constant`, with terms in [`Var`] order and no zero coefficient.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LinExpr {
    terms: Vec<(Var, i128)>,
    constant: i128,
}

impl LinExpr {
    /// The expression `c`.
    pub fn constant(c: i128) -> LinExpr {
        LinExpr {
            terms: Vec::new(),
            constant: c,
        }
    }

    /// The expression `v`.
    pub fn var(v: Var) -> LinExpr {
        LinExpr {
            terms: vec![(v, 1)],
            constant: 0,
        }
    }

    /// The sum of the given terms and `constant`, with like terms merged and zero terms dropped;
    /// `None` when a coefficient overflows.
    pub fn new(terms: impl IntoIterator<Item = (Var, i128)>, constant: i128) -> Option<LinExpr> {
        let mut e = LinExpr::constant(constant);
        for (v, c) in terms {
            e = e.add(&LinExpr {
                terms: vec![(v, c)],
                constant: 0,
            })?;
        }
        Some(e)
    }

    /// The terms, in [`Var`] order, each with a nonzero coefficient.
    pub fn terms(&self) -> &[(Var, i128)] {
        &self.terms
    }

    /// The constant term.
    pub fn constant_term(&self) -> i128 {
        self.constant
    }

    /// The constant, when the expression has no terms.
    pub fn as_constant(&self) -> Option<i128> {
        self.terms.is_empty().then_some(self.constant)
    }

    /// `self + other`.
    pub fn add(&self, other: &LinExpr) -> Option<LinExpr> {
        self.add_scaled(other, 1)
    }

    /// `self - other`.
    pub fn sub(&self, other: &LinExpr) -> Option<LinExpr> {
        self.add_scaled(other, -1)
    }

    /// `self + k * other`.
    pub fn add_scaled(&self, other: &LinExpr, k: i128) -> Option<LinExpr> {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        let (mut a, mut b) = (self.terms.iter().peekable(), other.terms.iter().peekable());
        loop {
            let next = match (a.peek(), b.peek()) {
                (None, None) => break,
                (Some(&&x), None) => {
                    a.next();
                    x
                }
                (None, Some(&&(v, c))) => {
                    b.next();
                    (v, c.checked_mul(k)?)
                }
                (Some(&&(va, ca)), Some(&&(vb, cb))) => {
                    if va < vb {
                        a.next();
                        (va, ca)
                    } else if vb < va {
                        b.next();
                        (vb, cb.checked_mul(k)?)
                    } else {
                        a.next();
                        b.next();
                        (va, ca.checked_add(cb.checked_mul(k)?)?)
                    }
                }
            };
            if next.1 != 0 {
                terms.push(next);
            }
        }
        let constant = self.constant.checked_add(other.constant.checked_mul(k)?)?;
        Some(LinExpr { terms, constant })
    }

    /// `k * self`.
    pub fn scale(&self, k: i128) -> Option<LinExpr> {
        LinExpr::constant(0).add_scaled(self, k)
    }

    /// `self + c`.
    pub fn plus(&self, c: i128) -> Option<LinExpr> {
        self.add(&LinExpr::constant(c))
    }

    /// The variables, in order.
    pub fn vars(&self) -> impl Iterator<Item = Var> + '_ {
        self.terms.iter().map(|(v, _)| *v)
    }

    /// The expression with each term divided by the gcd `g` of the coefficients and the constant
    /// rounded down (Chvátal-Gomory); `None` with no terms or on overflow.
    pub(crate) fn rounded(&self) -> Option<LinExpr> {
        let mut g: u128 = 0;
        for (_, c) in &self.terms {
            g = gcd(g, c.unsigned_abs());
        }
        let g = i128::try_from(g).ok().filter(|g| *g > 0)?;
        let terms = self.terms.iter().map(|(v, c)| (*v, c / g)).collect();
        Some(LinExpr {
            terms,
            constant: self.constant.div_euclid(g),
        })
    }
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// A linear fact: `expr >= 0`, or `expr = 0` when `eq`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constraint {
    /// The left side.
    pub expr: LinExpr,
    /// An equality rather than an inequality.
    pub eq: bool,
}

impl Constraint {
    /// `expr >= 0`.
    pub fn ge(expr: LinExpr) -> Constraint {
        Constraint { expr, eq: false }
    }

    /// `expr = 0`.
    pub fn eq(expr: LinExpr) -> Constraint {
        Constraint { expr, eq: true }
    }

    /// Whether the fact is false by itself: no terms, and a negative constant (or a nonzero one
    /// for an equality). This is the close rule (D3 rule 4).
    pub fn is_contradiction(&self) -> bool {
        match self.expr.as_constant() {
            Some(c) if self.eq => c != 0,
            Some(c) => c < 0,
            None => false,
        }
    }
}

impl Display for LinExpr {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        for (i, (v, c)) in self.terms.iter().enumerate() {
            let mag = c.unsigned_abs();
            match (i, *c < 0) {
                (0, false) => {}
                (0, true) => f.write_str("-")?,
                (_, false) => f.write_str(" + ")?,
                (_, true) => f.write_str(" - ")?,
            }
            if mag != 1 {
                write!(f, "{mag}*")?;
            }
            v.fmt(f)?;
        }
        let c = self.constant;
        match (self.terms.is_empty(), c < 0) {
            (true, _) => write!(f, "{c}"),
            (false, _) if c == 0 => Ok(()),
            (false, false) => write!(f, " + {c}"),
            (false, true) => write!(f, " - {}", c.unsigned_abs()),
        }
    }
}

impl Display for Constraint {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{} {} 0", self.expr, if self.eq { "=" } else { ">=" })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sums_merge_like_terms_and_drop_zeros() {
        let a = LinExpr::new([(Var::Local(1), 2), (Var::Len(0), -1)], 3).unwrap();
        let b = LinExpr::new([(Var::Local(1), -2), (Var::Fresh(0), 1)], -3).unwrap();
        let s = a.add(&b).unwrap();
        assert_eq!(s.to_string(), "-len(%0) + $0");
        assert_eq!(LinExpr::constant(-5).to_string(), "-5");
        assert_eq!(a.to_string(), "2*%1 - len(%0) + 3");
    }

    #[test]
    fn overflow_is_none() {
        let a = LinExpr::new([(Var::Local(0), i128::MAX)], 0).unwrap();
        assert!(a.add(&a).is_none());
        assert!(a.scale(2).is_none());
        assert!(LinExpr::constant(i128::MIN).scale(-1).is_none());
    }

    #[test]
    fn rounding_divides_by_the_gcd_and_floors() {
        let e = LinExpr::new([(Var::Local(0), 4), (Var::Local(1), -6)], -1).unwrap();
        assert_eq!(e.rounded().unwrap().to_string(), "2*%0 - 3*%1 - 1");
        let e = LinExpr::new([(Var::Local(0), 2)], -1).unwrap();
        assert_eq!(e.rounded().unwrap().to_string(), "%0 - 1");
        let e = LinExpr::new([(Var::Local(0), -2)], 1).unwrap();
        assert_eq!(e.rounded().unwrap().to_string(), "-%0");
        assert!(LinExpr::constant(3).rounded().is_none());
        let e = LinExpr::new([(Var::Local(0), i128::MIN)], 0).unwrap();
        assert!(e.rounded().is_none());
    }
}
