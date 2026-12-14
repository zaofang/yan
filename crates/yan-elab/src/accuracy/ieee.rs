//! The rewrite rules of the accuracy lint's e-graph search (R613) and the facts that guard them.
//!
//! Every rule is an identity of IEEE 754 arithmetic computed exactly: with each operation
//! evaluated on the extended reals and never rounded, under the standard's rules for signed
//! zeros (clause 6.3), infinities (6.1) and invalid operations (7.2), both sides give the same
//! value, the sign of zero and the sign of a NaN included, on every operand. Yan fixes what 6.3
//! leaves open (11.1): an arithmetic operation's NaN result is the canonical +NaN, and `neg`
//! reverses a NaN's sign, so `-(a * b)` and `-a * b` differ when the product is a NaN. A rewrite built from these rules therefore differs from
//! the original only in rounding, overflow and underflow included, which is the error W852
//! measures; it never trades `inf - inf` for `0.0` or `-0.0 + 0.0` for `-0.0`.
//!
//! A rule that holds only for some operands (`x - x` is `0.0` only for a finite `x`) carries a
//! guard. The guard reads [`Fact`]s: bounds on the exact value of each e-class over the inputs
//! the function's `pre` clauses admit, kept by the [`Facts`] analysis. Guards are monotone, so
//! a guard that holds for a class's fact holds for every value the class takes. The tests below
//! check every rule against an exact evaluator on signed zeros, infinities, NaN and finite values.

use egg::{Analysis, ConditionalApplier, DidMerge, EGraph, Id, Pattern, Rewrite, Subst, Var};

use super::Fp;

/// What the exact value of an expression can be: a NaN, +inf, -inf, -0.0, or a real number in
/// a closed interval (where 0 is +0.0). `xnan` says a NaN other than the canonical +NaN is
/// possible: arithmetic returns only the canonical NaN (11.1), while `neg` and an input can give
/// any NaN, so `xnan` implies `nan`. An infinite end of the interval means the real values are
/// unbounded on that side, not that infinity is a value; `pinf` and `ninf` say that.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Fact {
    pub real: Option<(f64, f64)>,
    pub nan: bool,
    pub xnan: bool,
    pub pinf: bool,
    pub ninf: bool,
    pub nzero: bool,
}

/// The lower bound of a computed bound `x`, one step outward unless it is exact (zero or infinite).
fn lower(x: f64) -> f64 {
    if x == 0.0 || x.is_infinite() {
        x
    } else {
        x.next_down()
    }
}

fn upper(x: f64) -> f64 {
    if x == 0.0 || x.is_infinite() {
        x
    } else {
        x.next_up()
    }
}

/// The hull of `(lo, hi)` pairs; a lower bound that overflowed to +inf is still a real one.
fn hull(parts: impl IntoIterator<Item = (f64, f64)>) -> Option<(f64, f64)> {
    parts
        .into_iter()
        .map(|(lo, hi)| (lo.min(f64::MAX), hi.max(-f64::MAX)))
        .reduce(|(a, b), (c, d)| (a.min(c), b.max(d)))
}

/// Outward bounds of the product of two interval ends; an exact zero factor gives an exact zero,
/// and an unbounded end times a nonzero one stays unbounded.
fn mul_ends(x: f64, y: f64) -> (f64, f64) {
    if x == 0.0 || y == 0.0 {
        return (0.0, 0.0);
    }
    let p = x * y;
    if p.is_infinite() {
        return (p, p);
    }
    (p.next_down(), p.next_up())
}

/// Outward bounds of the quotient of two finite interval ends, the divisor nonzero: a quotient
/// that underflowed to zero widens to the least subnormals around it.
fn div_ends(x: f64, y: f64) -> (f64, f64) {
    if x == 0.0 {
        return (0.0, 0.0);
    }
    let q = x / y;
    if q.is_infinite() {
        return (q, q);
    }
    (q.next_down(), q.next_up())
}

impl Fact {
    /// Any value at all.
    pub fn top() -> Fact {
        Fact {
            real: Some((f64::NEG_INFINITY, f64::INFINITY)),
            nan: true,
            xnan: true,
            pinf: true,
            ninf: true,
            nzero: true,
        }
    }

    /// Exactly the binary64 value `v`.
    pub fn point(v: f64) -> Fact {
        let none = Fact {
            real: None,
            nan: false,
            xnan: false,
            pinf: false,
            ninf: false,
            nzero: false,
        };
        if v.is_nan() {
            Fact {
                nan: true,
                xnan: v.to_bits() != yan_rt::nan::F64.to_bits(),
                ..none
            }
        } else if v == f64::INFINITY {
            Fact { pinf: true, ..none }
        } else if v == f64::NEG_INFINITY {
            Fact { ninf: true, ..none }
        } else if v == 0.0 && v.is_sign_negative() {
            Fact {
                nzero: true,
                ..none
            }
        } else {
            Fact {
                real: Some((v, v)),
                ..none
            }
        }
    }

    /// A parameter whose `pre` clauses bound it to `[lo, hi]`: `lower` and `upper` say whether
    /// a clause set that side, which also rules out the infinity beyond it, and any comparison
    /// rules out NaN.
    pub fn param(lo: f64, hi: f64, lower_set: bool, upper_set: bool) -> Fact {
        Fact {
            real: (lo <= hi).then_some((lo, hi)),
            nan: !(lower_set || upper_set),
            xnan: !(lower_set || upper_set),
            pinf: !upper_set,
            ninf: !lower_set,
            nzero: lo <= 0.0 && hi >= 0.0,
        }
    }

    /// +0.0 is a possible value.
    pub fn has_zero(&self) -> bool {
        self.real.is_some_and(|(lo, hi)| lo <= 0.0 && hi >= 0.0)
    }

    fn zero_any(&self) -> bool {
        self.nzero || self.has_zero()
    }

    fn finite_any(&self) -> bool {
        self.real.is_some() || self.nzero
    }

    fn inf_any(&self) -> bool {
        self.pinf || self.ninf
    }

    /// A finite value with the sign bit clear (+0.0 included) is possible.
    fn pos_finite(&self) -> bool {
        self.real.is_some_and(|(_, hi)| hi >= 0.0)
    }

    /// A finite value with the sign bit set (-0.0 included) is possible.
    fn neg_finite(&self) -> bool {
        self.nzero || self.real.is_some_and(|(lo, _)| lo < 0.0)
    }

    /// A value above zero (+inf included) is possible.
    fn above(&self) -> bool {
        self.pinf || self.real.is_some_and(|(_, hi)| hi > 0.0)
    }

    /// A value below zero (-inf included) is possible.
    fn below(&self) -> bool {
        self.ninf || self.real.is_some_and(|(lo, _)| lo < 0.0)
    }

    /// A finite value other than zero is possible.
    fn nonzero_finite(&self) -> bool {
        self.real.is_some_and(|(lo, hi)| lo < 0.0 || hi > 0.0)
    }

    /// Never NaN and never infinite.
    pub fn finite(&self) -> bool {
        !self.nan && !self.pinf && !self.ninf
    }

    /// Every value other than NaN is above zero; +inf is allowed.
    pub fn positive(&self) -> bool {
        !self.nzero && !self.ninf && self.real.is_none_or(|(lo, _)| lo > 0.0)
    }

    /// Neither zero is a possible value.
    pub fn nonzero(&self) -> bool {
        !self.nzero && !self.has_zero()
    }

    /// Values both facts allow; each covers the class, so their meet does too.
    fn meet(&self, o: &Fact) -> Fact {
        let real = match (self.real, o.real) {
            (Some((a, b)), Some((c, d))) => {
                let (lo, hi) = (a.max(c), b.min(d));
                (lo <= hi).then_some((lo, hi))
            }
            _ => None,
        };
        Fact {
            real,
            nan: self.nan && o.nan,
            xnan: self.xnan && o.xnan,
            pinf: self.pinf && o.pinf,
            ninf: self.ninf && o.ninf,
            nzero: self.nzero && o.nzero,
        }
    }

    pub fn neg(&self) -> Fact {
        let mut real = self.real.map(|(lo, hi)| (-hi, -lo));
        if self.nzero {
            real = hull(real.into_iter().chain([(0.0, 0.0)]));
        }
        Fact {
            real,
            nan: self.nan,
            // Negating the canonical NaN gives -NaN.
            xnan: self.nan,
            pinf: self.ninf,
            ninf: self.pinf,
            nzero: self.has_zero(),
        }
    }

    pub fn add(&self, o: &Fact) -> Fact {
        let a = self;
        let mut parts = Vec::new();
        if let (Some((p, q)), Some((r, s))) = (a.real, o.real) {
            parts.push((lower(p + r), upper(q + s)));
        }
        // x + -0.0 is x for every finite x, +0.0 included.
        if o.nzero {
            parts.extend(a.real);
        }
        if a.nzero {
            parts.extend(o.real);
        }
        Fact {
            real: hull(parts),
            nan: a.nan || o.nan || (a.pinf && o.ninf) || (a.ninf && o.pinf),
            xnan: false,
            pinf: (a.pinf && (o.finite_any() || o.pinf)) || (o.pinf && (a.finite_any() || a.pinf)),
            ninf: (a.ninf && (o.finite_any() || o.ninf)) || (o.ninf && (a.finite_any() || a.ninf)),
            // An exact sum of zero is +0.0 under roundTiesToEven unless both terms are -0.0.
            nzero: a.nzero && o.nzero,
        }
    }

    pub fn sub(&self, o: &Fact) -> Fact {
        self.add(&o.neg())
    }

    pub fn mul(&self, o: &Fact) -> Fact {
        let a = self;
        let mut parts = Vec::new();
        if let (Some((p, q)), Some((r, s))) = (a.real, o.real) {
            let ends = [
                mul_ends(p, r),
                mul_ends(p, s),
                mul_ends(q, r),
                mul_ends(q, s),
            ];
            parts.push((
                ends.iter().map(|e| e.0).fold(f64::INFINITY, f64::min),
                ends.iter().map(|e| e.1).fold(f64::NEG_INFINITY, f64::max),
            ));
        }
        let zero = (a.zero_any() && o.finite_any()) || (o.zero_any() && a.finite_any());
        if zero {
            parts.push((0.0, 0.0));
        }
        let pos = |f: &Fact| f.above();
        let neg = |f: &Fact| f.below();
        Fact {
            real: hull(parts),
            nan: a.nan || o.nan || (a.inf_any() && o.zero_any()) || (o.inf_any() && a.zero_any()),
            xnan: false,
            pinf: (a.pinf && pos(o))
                || (a.ninf && neg(o))
                || (o.pinf && pos(a))
                || (o.ninf && neg(a)),
            ninf: (a.pinf && neg(o))
                || (a.ninf && pos(o))
                || (o.pinf && neg(a))
                || (o.ninf && pos(a)),
            nzero: (a.nzero && o.pos_finite())
                || (a.has_zero() && o.neg_finite())
                || (o.nzero && a.pos_finite())
                || (o.has_zero() && a.neg_finite()),
        }
    }

    pub fn div(&self, o: &Fact) -> Fact {
        let a = self;
        let mut parts = Vec::new();
        if let (Some((p, q)), Some((r, s))) = (a.real, o.real)
            && (a.nonzero_finite() && o.nonzero_finite())
        {
            let bounded = [p, q, r, s].iter().all(|x| x.is_finite());
            if !bounded || (r <= 0.0 && s >= 0.0) {
                parts.push((f64::NEG_INFINITY, f64::INFINITY));
            } else {
                let ends = [
                    div_ends(p, r),
                    div_ends(p, s),
                    div_ends(q, r),
                    div_ends(q, s),
                ];
                parts.push((
                    ends.iter().map(|e| e.0).fold(f64::INFINITY, f64::min),
                    ends.iter().map(|e| e.1).fold(f64::NEG_INFINITY, f64::max),
                ));
            }
        }
        // A zero quotient: a zero over a nonzero, or a finite value over an infinity.
        let zero_num = a.zero_any() && (o.nonzero_finite() || o.inf_any());
        let over_inf = a.finite_any() && o.inf_any();
        if zero_num || over_inf {
            parts.push((0.0, 0.0));
        }
        // An infinite quotient: an infinity over a finite value, or a nonzero over a zero.
        let inf = (a.inf_any() && o.finite_any())
            || ((a.nonzero_finite() || a.inf_any()) && o.zero_any());
        Fact {
            real: hull(parts),
            nan: a.nan || o.nan || (a.zero_any() && o.zero_any()) || (a.inf_any() && o.inf_any()),
            xnan: false,
            pinf: inf,
            ninf: inf,
            nzero: (a.nzero && (o.above()))
                || (a.has_zero() && o.below())
                || (over_inf && ((a.pos_finite() && o.ninf) || (a.neg_finite() && o.pinf))),
        }
    }

    pub fn sqrt(&self) -> Fact {
        let real = self
            .real
            .filter(|&(_, hi)| hi >= 0.0)
            .map(|(lo, hi)| (lower(lo.max(0.0).sqrt()), upper(hi.sqrt())));
        Fact {
            real,
            nan: self.nan || self.ninf || self.real.is_some_and(|(lo, _)| lo < 0.0),
            xnan: false,
            pinf: self.pinf,
            ninf: false,
            nzero: self.nzero,
        }
    }
}

/// The e-class analysis: a [`Fact`] per class, from the parameters' `pre` bounds.
pub(super) struct Facts {
    pub params: Vec<(String, Fact)>,
}

impl Facts {
    fn leaf(&self, s: &str) -> Fact {
        match self.params.iter().find(|(p, _)| p == s) {
            Some((_, f)) => *f,
            None => s.parse::<f64>().map_or_else(|_| Fact::top(), Fact::point),
        }
    }
}

impl Analysis<Fp> for Facts {
    type Data = Fact;

    fn make(eg: &mut EGraph<Fp, Self>, n: &Fp, _: Id) -> Fact {
        let d = |i: &Id| eg[*i].data;
        match n {
            Fp::Add([a, b]) => d(a).add(&d(b)),
            Fp::Sub([a, b]) => d(a).sub(&d(b)),
            Fp::Mul([a, b]) => d(a).mul(&d(b)),
            Fp::Div([a, b]) => d(a).div(&d(b)),
            Fp::Neg(a) => d(a).neg(),
            Fp::Sqrt(a) => d(a).sqrt(),
            Fp::Leaf(s) => eg.analysis.leaf(s.as_str()),
        }
    }

    fn merge(&mut self, a: &mut Fact, b: Fact) -> DidMerge {
        let m = a.meet(&b);
        let did = DidMerge(m != *a, m != b);
        *a = m;
        did
    }
}

/// A rule's side condition over the facts of its pattern variables, named without the `?`.
pub(super) type Guard = fn(&dyn Fn(&str) -> Fact) -> bool;

/// A rewrite rule: `lhs` to `rhs`, and back when `both`, where `guard` holds.
pub(super) struct Rule {
    pub name: String,
    pub lhs: String,
    pub rhs: String,
    pub both: bool,
    pub guard: Option<Guard>,
}

fn rule(name: &str, lhs: &str, rhs: &str, both: bool, guard: Option<Guard>) -> Rule {
    Rule {
        name: name.to_owned(),
        lhs: lhs.to_owned(),
        rhs: rhs.to_owned(),
        both,
        guard,
    }
}

/// Every rule of the search. Rules dropped as not IEEE identities and not guardable, with the
/// operands that break them, are listed in `dropped` in the tests.
pub(super) fn table() -> Vec<Rule> {
    let mut rs = vec![
        rule("comm-add", "(+ ?a ?b)", "(+ ?b ?a)", false, None),
        rule("comm-mul", "(* ?a ?b)", "(* ?b ?a)", false, None),
        rule("neg-neg", "(neg (neg ?a))", "?a", false, None),
        rule(
            "assoc-add",
            "(+ ?a (+ ?b ?c))",
            "(+ (+ ?a ?b) ?c)",
            true,
            None,
        ),
        rule(
            "assoc-mul",
            "(* ?a (* ?b ?c))",
            "(* (* ?a ?b) ?c)",
            true,
            None,
        ),
        rule("sub-as-add", "(- ?a ?b)", "(+ ?a (neg ?b))", true, None),
        // A NaN product or quotient is the canonical +NaN, and `neg` makes it -NaN (11.1).
        rule(
            "neg-mul",
            "(neg (* ?a ?b))",
            "(* (neg ?a) ?b)",
            true,
            Some(|f| !f("a").mul(&f("b")).nan),
        ),
        rule(
            "neg-div",
            "(neg (/ ?a ?b))",
            "(/ (neg ?a) ?b)",
            true,
            Some(|f| !f("a").div(&f("b")).nan),
        ),
        rule(
            "mul-div",
            "(* ?a (/ ?b ?c))",
            "(/ (* ?a ?b) ?c)",
            true,
            None,
        ),
        // inf - inf and NaN - NaN are NaN.
        rule(
            "sub-self",
            "(- ?a ?a)",
            "0.0",
            false,
            Some(|f| f("a").finite()),
        ),
        rule(
            "add-inverse",
            "(+ ?a (neg ?a))",
            "0.0",
            false,
            Some(|f| f("a").finite()),
        ),
        // (a + -0.0) - a is +0.0; (a + -NaN) - a is +NaN.
        rule(
            "cancel-left",
            "(- (+ ?a ?b) ?a)",
            "?b",
            false,
            Some(|f| f("a").finite() && !f("b").nzero && !f("b").xnan),
        ),
        rule(
            "cancel-right",
            "(- (+ ?a ?b) ?b)",
            "?a",
            false,
            Some(|f| f("b").finite() && !f("a").nzero && !f("a").xnan),
        ),
        // (a - 0.0) - a is +0.0, -(0.0) is -0.0; (a - NaN) - a is +NaN, -NaN is -NaN.
        rule(
            "cancel-sub",
            "(- (- ?a ?b) ?a)",
            "(neg ?b)",
            false,
            Some(|f| f("a").finite() && !f("b").has_zero() && !f("b").nan),
        ),
        rule(
            "cancel-under",
            "(- ?a (+ ?a ?b))",
            "(neg ?b)",
            false,
            Some(|f| f("a").finite() && !f("b").has_zero() && !f("b").nan),
        ),
        // sqrt(-1)^2 is NaN, sqrt(-0.0)^2 is +0.0, sqrt(-NaN)^2 is +NaN.
        rule(
            "sqrt-square",
            "(* (sqrt ?a) (sqrt ?a))",
            "?a",
            false,
            Some(|f| {
                let a = f("a");
                !a.xnan && !a.ninf && !a.nzero && a.real.is_none_or(|(lo, _)| lo >= 0.0)
            }),
        ),
        // sqrt(0) - sqrt(0) is 0, the conjugate 0 / 0.
        rule(
            "sqrt-conjugate",
            "(- (sqrt ?a) (sqrt ?b))",
            "(/ (- ?a ?b) (+ (sqrt ?a) (sqrt ?b)))",
            false,
            Some(|f| {
                let (a, b) = (f("a"), f("b"));
                a.finite() && b.finite() && (a.positive() || b.positive())
            }),
        ),
        rule(
            "sub-fractions",
            "(- (/ ?a ?b) (/ ?c ?d))",
            "(/ (- (* ?a ?d) (* ?b ?c)) (* ?b ?d))",
            false,
            Some(|f| {
                let (b, d) = (f("b"), f("d"));
                b.finite() && b.positive() && d.finite() && d.positive()
            }),
        ),
        // -(1 + -1) is -0.0, -1 + 1 is +0.0; -(NaN + 1) is -NaN, -NaN + -1 is +NaN.
        rule(
            "neg-add",
            "(neg (+ ?a ?b))",
            "(+ (neg ?a) (neg ?b))",
            true,
            Some(|f| {
                let s = f("a").add(&f("b"));
                s.nonzero() && !s.nan
            }),
        ),
        // -1 * (1 + -1) is -0.0, -1 * 1 + -1 * -1 is +0.0.
        rule(
            "distribute",
            "(* ?a (+ ?b ?c))",
            "(+ (* ?a ?b) (* ?a ?c))",
            true,
            Some(|f| {
                let a = f("a");
                a.finite() && a.positive()
            }),
        ),
        // (-1)^2 - 1^2 is +0.0, (-1 + 1) * (-1 - 1) is -0.0.
        rule(
            "squares",
            "(- (* ?a ?a) (* ?b ?b))",
            "(* (+ ?a ?b) (- ?a ?b))",
            true,
            Some(|f| {
                let (a, b) = (f("a"), f("b"));
                a.finite() && b.finite() && a.add(&b).positive() && a.add(&b).nonzero()
            }),
        ),
        // 1/-1 + -1/-1 is +0.0, (1 + -1)/-1 is -0.0; 0/inf + -1/inf is +0.0, -1/inf is -0.0.
        rule(
            "add-fractions",
            "(+ (/ ?a ?c) (/ ?b ?c))",
            "(/ (+ ?a ?b) ?c)",
            true,
            Some(|f| {
                let c = f("c");
                c.finite() && c.positive()
            }),
        ),
    ];
    // Literals keep their spelling, so each spelling of zero and one gets its identities.
    for (zero, one) in [("0", "1"), ("0.0", "1.0")] {
        // -NaN * 1 is the canonical +NaN (11.1).
        rs.push(rule(
            &format!("mul-one-{one}"),
            &format!("(* ?a {one})"),
            "?a",
            false,
            Some(|f| !f("a").xnan),
        ));
        rs.push(rule(
            &format!("div-one-{one}"),
            &format!("(/ ?a {one})"),
            "?a",
            false,
            Some(|f| !f("a").xnan),
        ));
        // -0.0 + 0.0 is +0.0, -NaN + 0.0 is +NaN.
        rs.push(rule(
            &format!("add-zero-{one}"),
            &format!("(+ ?a {zero})"),
            "?a",
            false,
            Some(|f| !f("a").nzero && !f("a").xnan),
        ));
    }
    rs
}

/// The table as egg rewrites over the [`Facts`] analysis.
pub(super) fn rewrites() -> Vec<Rewrite<Fp, Facts>> {
    let mut out = Vec::new();
    for r in table() {
        let mut dirs = vec![(r.name.clone(), &r.lhs, &r.rhs)];
        if r.both {
            dirs.push((format!("{}-rev", r.name), &r.rhs, &r.lhs));
        }
        for (name, lhs, rhs) in dirs {
            let lhs: Pattern<Fp> = lhs.parse().expect("a rule pattern");
            let rhs: Pattern<Fp> = rhs.parse().expect("a rule pattern");
            let rw = match r.guard {
                None => Rewrite::new(name, lhs, rhs),
                Some(guard) => {
                    let condition = move |eg: &mut EGraph<Fp, Facts>, _: Id, s: &Subst| {
                        guard(&|v: &str| {
                            let var: Var = format!("?{v}").parse().expect("a variable");
                            eg[s[var]].data
                        })
                    };
                    Rewrite::new(
                        name,
                        lhs,
                        ConditionalApplier {
                            condition,
                            applier: rhs,
                        },
                    )
                }
            };
            out.push(rw.expect("a well-formed rule"));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;

    use egg::{ENodeOrVar, RecExpr};
    use num_bigint::BigInt;
    use num_traits::{Signed, Zero};

    use super::*;

    /// A value of exact IEEE arithmetic: a NaN, a signed infinity, a signed zero, or a nonzero
    /// rational `n / d` with `d > 0`.
    #[derive(Clone, Debug)]
    enum Ev {
        /// A NaN and its sign bit; every other bit is the canonical NaN's (11.1).
        Nan(bool),
        Inf(bool),
        Zero(bool),
        Fin(BigInt, BigInt),
    }

    fn of(x: f64) -> Ev {
        if x.is_nan() {
            Ev::Nan(x.is_sign_negative())
        } else if x.is_infinite() {
            Ev::Inf(x < 0.0)
        } else if x == 0.0 {
            Ev::Zero(x.is_sign_negative())
        } else {
            let (n, d) = ratio(x);
            Ev::Fin(n, d)
        }
    }

    /// A finite `x` as an exact fraction.
    fn ratio(x: f64) -> (BigInt, BigInt) {
        let b = x.to_bits();
        let exp = ((b >> 52) & 0x7ff) as i64;
        let frac = (b & ((1 << 52) - 1)) as i64;
        let (m, e) = if exp == 0 {
            (frac, -1074)
        } else {
            (frac | 1 << 52, exp - 1075)
        };
        let m = BigInt::from(if x < 0.0 { -m } else { m });
        if e >= 0 {
            (m << e as usize, BigInt::from(1))
        } else {
            (m, BigInt::from(1) << (-e) as usize)
        }
    }

    fn fin(n: BigInt, d: BigInt) -> Ev {
        if n.is_zero() {
            Ev::Zero(false)
        } else {
            Ev::Fin(n, d)
        }
    }

    fn neg_of(a: &Ev) -> bool {
        match a {
            Ev::Nan(_) => false,
            Ev::Inf(s) | Ev::Zero(s) => *s,
            Ev::Fin(n, _) => n.is_negative(),
        }
    }

    fn eneg(a: Ev) -> Ev {
        match a {
            Ev::Nan(s) => Ev::Nan(!s),
            Ev::Inf(s) => Ev::Inf(!s),
            Ev::Zero(s) => Ev::Zero(!s),
            Ev::Fin(n, d) => Ev::Fin(-n, d),
        }
    }

    fn eadd(a: Ev, b: Ev) -> Ev {
        use Ev::*;
        match (a, b) {
            (Nan(_), _) | (_, Nan(_)) => Nan(false),
            (Inf(s), Inf(t)) => {
                if s == t {
                    Inf(s)
                } else {
                    Nan(false)
                }
            }
            (Inf(s), _) | (_, Inf(s)) => Inf(s),
            (Zero(s), Zero(t)) => Zero(s && t),
            (Zero(_), x) | (x, Zero(_)) => x,
            (Fin(n, d), Fin(m, e)) => fin(&n * &e + &m * &d, d * e),
        }
    }

    fn emul(a: Ev, b: Ev) -> Ev {
        use Ev::*;
        let s = neg_of(&a) != neg_of(&b);
        match (a, b) {
            (Nan(_), _) | (_, Nan(_)) => Nan(false),
            (Inf(_), Zero(_)) | (Zero(_), Inf(_)) => Nan(false),
            (Inf(_), _) | (_, Inf(_)) => Inf(s),
            (Zero(_), _) | (_, Zero(_)) => Zero(s),
            (Fin(n, d), Fin(m, e)) => Fin(n * m, d * e),
        }
    }

    fn ediv(a: Ev, b: Ev) -> Ev {
        use Ev::*;
        let s = neg_of(&a) != neg_of(&b);
        match (a, b) {
            (Nan(_), _) | (_, Nan(_)) | (Inf(_), Inf(_)) | (Zero(_), Zero(_)) => Nan(false),
            (Inf(_), _) => Inf(s),
            (_, Inf(_)) => Zero(s),
            (Zero(_), _) => Zero(s),
            (Fin(..), Zero(_)) => Inf(s),
            (Fin(n, d), Fin(m, e)) => {
                let (n, d) = (n * &e, d * m);
                if d.is_negative() {
                    Fin(-n, -d)
                } else {
                    Fin(n, d)
                }
            }
        }
    }

    /// `None` when the root is irrational: the evaluator is exact or silent.
    fn esqrt(a: Ev) -> Option<Ev> {
        use Ev::*;
        Some(match a {
            Nan(_) | Inf(true) => Nan(false),
            Inf(false) => Inf(false),
            Zero(s) => Zero(s),
            Fin(n, _) if n.is_negative() => Nan(false),
            Fin(n, d) => {
                let p = &n * &d;
                let r = p.sqrt();
                if &r * &r != p {
                    return None;
                }
                Fin(r, d)
            }
        })
    }

    fn same(a: &Ev, b: &Ev) -> bool {
        match (a, b) {
            (Ev::Nan(s), Ev::Nan(t)) => s == t,
            (Ev::Inf(s), Ev::Inf(t)) | (Ev::Zero(s), Ev::Zero(t)) => s == t,
            (Ev::Fin(n, d), Ev::Fin(m, e)) => n * e == m * d,
            _ => false,
        }
    }

    fn cmp(n: &BigInt, d: &BigInt, x: f64) -> Ordering {
        let (m, e) = ratio(x);
        (n * e).cmp(&(m * d))
    }

    /// The fact allows the value.
    fn allows(f: &Fact, v: &Ev) -> bool {
        match v {
            Ev::Nan(false) => f.nan,
            Ev::Nan(true) => f.xnan,
            Ev::Inf(false) => f.pinf,
            Ev::Inf(true) => f.ninf,
            Ev::Zero(true) => f.nzero,
            Ev::Zero(false) => f.has_zero(),
            Ev::Fin(n, d) => f.real.is_some_and(|(lo, hi)| {
                (lo == f64::NEG_INFINITY || cmp(n, d, lo) != Ordering::Less)
                    && (hi == f64::INFINITY || cmp(n, d, hi) != Ordering::Greater)
            }),
        }
    }

    type Env<'e> = &'e dyn Fn(&str) -> Ev;

    /// An operation's name, transfer function and exact evaluator.
    type Op = (&'static str, fn(&Fact, &Fact) -> Fact, fn(Ev, Ev) -> Ev);

    fn eval(p: &RecExpr<ENodeOrVar<Fp>>, env: Env) -> Option<Ev> {
        let mut v: Vec<Ev> = Vec::new();
        for n in p.as_ref() {
            let at = |i: &Id| v[usize::from(*i)].clone();
            let x = match n {
                ENodeOrVar::Var(var) => env(&var.to_string()[1..]),
                ENodeOrVar::ENode(n) => match n {
                    Fp::Add([a, b]) => eadd(at(a), at(b)),
                    Fp::Sub([a, b]) => eadd(at(a), eneg(at(b))),
                    Fp::Mul([a, b]) => emul(at(a), at(b)),
                    Fp::Div([a, b]) => ediv(at(a), at(b)),
                    Fp::Neg(a) => eneg(at(a)),
                    Fp::Sqrt(a) => esqrt(at(a))?,
                    Fp::Leaf(s) => of(s.as_str().parse().unwrap()),
                },
            };
            v.push(x);
        }
        v.pop()
    }

    /// Signed zeros, infinities, NaN, values whose roots are rational and values whose sums and
    /// differences cancel.
    const VALUES: [f64; 11] = [
        yan_rt::nan::F64,
        -yan_rt::nan::F64,
        f64::INFINITY,
        f64::NEG_INFINITY,
        0.0,
        -0.0,
        1.0,
        -1.0,
        2.0,
        4.0,
        0.25,
    ];

    fn vars(p: &Pattern<Fp>) -> Vec<String> {
        p.vars()
            .iter()
            .map(|v| v.to_string()[1..].to_owned())
            .collect()
    }

    /// Every assignment of `VALUES` to `names`.
    fn assignments(names: &[String]) -> Vec<Vec<f64>> {
        let mut out = vec![vec![]];
        for _ in names {
            out = out
                .into_iter()
                .flat_map(|a| VALUES.iter().map(move |&v| [a.clone(), vec![v]].concat()))
                .collect();
        }
        out
    }

    /// The assignments where both sides differ though the guard (if any) holds.
    fn counterexamples(lhs: &str, rhs: &str, guard: Option<Guard>) -> Vec<String> {
        let (l, r): (Pattern<Fp>, Pattern<Fp>) = (lhs.parse().unwrap(), rhs.parse().unwrap());
        let mut names = vars(&l);
        for n in vars(&r) {
            if !names.contains(&n) {
                names.push(n);
            }
        }
        let mut bad = Vec::new();
        for vals in assignments(&names) {
            let get = |v: &str| vals[names.iter().position(|n| n == v).unwrap()];
            if let Some(g) = guard
                && !g(&|v| Fact::point(get(v)))
            {
                continue;
            }
            let env = |v: &str| of(get(v));
            let (Some(a), Some(b)) = (eval(&l.ast, &env), eval(&r.ast, &env)) else {
                continue;
            };
            if !same(&a, &b) {
                bad.push(format!("{names:?} = {vals:?}: {a:?} vs {b:?}"));
            }
        }
        bad
    }

    #[test]
    fn every_rule_is_an_exact_ieee_identity_where_its_guard_holds() {
        let bad: Vec<String> = table()
            .into_iter()
            .filter_map(|r| {
                let bad = counterexamples(&r.lhs, &r.rhs, r.guard);
                (!bad.is_empty()).then(|| format!("{}: {}", r.name, bad[0]))
            })
            .collect();
        assert!(bad.is_empty(), "{}", bad.join("\n"));
    }

    #[test]
    fn every_guard_is_needed() {
        for r in table().into_iter().filter(|r| r.guard.is_some()) {
            assert!(
                !counterexamples(&r.lhs, &r.rhs, None).is_empty(),
                "{} needs no guard",
                r.name
            );
        }
    }

    /// The rules the search used to have that are no IEEE identity, each with an operand that
    /// shows it; each is in the table only with the guard that rules that operand out.
    #[test]
    fn dropped_rules_fail_without_their_guards() {
        let dropped = [
            ("(- ?a ?a)", "0.0"),
            ("(+ ?a 0.0)", "?a"),
            ("(* (sqrt ?a) (sqrt ?a))", "?a"),
            ("(- (+ ?a ?b) ?a)", "?b"),
            ("(neg (+ ?a ?b))", "(+ (neg ?a) (neg ?b))"),
        ];
        for (l, r) in dropped {
            assert!(!counterexamples(l, r, None).is_empty(), "{l}");
        }
    }

    /// The transfer functions cover the exact result of every pair of values they cover.
    #[test]
    fn facts_cover_exact_results() {
        let extra = [3.0, -0.5, 1e300, -1e-300, 5e-324, f64::MAX, -f64::MAX];
        let xs: Vec<f64> = VALUES.iter().chain(&extra).copied().collect();
        let ranges = [
            Fact::param(-2.0, 3.0, true, true),
            Fact::param(0.0, 1.0, true, true),
            Fact::param(1.0, f64::MAX, true, false),
            Fact::param(-f64::MAX, -1.0, false, true),
            Fact::param(-f64::MAX, f64::MAX, false, false),
        ];
        let mut facts: Vec<(Fact, Vec<f64>)> =
            xs.iter().map(|&x| (Fact::point(x), vec![x])).collect();
        for f in ranges {
            let members: Vec<f64> = xs.iter().copied().filter(|x| allows(&f, &of(*x))).collect();
            facts.push((f, members));
        }
        let ops: [Op; 4] = [
            ("+", Fact::add, eadd),
            ("*", Fact::mul, emul),
            ("/", Fact::div, ediv),
            ("-", Fact::sub, |a, b| eadd(a, eneg(b))),
        ];
        for (fa, xa) in &facts {
            for &x in xa {
                assert!(allows(&fa.neg(), &eneg(of(x))), "neg {x}");
                if let Some(s) = esqrt(of(x)) {
                    assert!(allows(&fa.sqrt(), &s), "sqrt {x}: {:?}", fa.sqrt());
                }
            }
            for (fb, xb) in &facts {
                for (name, f, e) in &ops {
                    let got = f(fa, fb);
                    for &x in xa {
                        for &y in xb {
                            assert!(allows(&got, &e(of(x), of(y))), "{x} {name} {y}: {got:?}");
                        }
                    }
                }
            }
        }
    }

    /// Arithmetic returns only the canonical NaN and `neg` may not (#2900 item 6), so
    /// `(a * b) * 1.0` is `a * b` for any inputs while `-a * 1.0` stays as written.
    #[test]
    fn only_a_non_canonical_nan_blocks_the_bare_operand_rules() {
        let top = Fact::top();
        let p = top.mul(&top);
        assert!(p.nan && !p.xnan);
        assert!(p.neg().xnan && p.sqrt().nan && !p.sqrt().xnan);
        assert!(!Fact::point(yan_rt::nan::F64).xnan && Fact::point(-yan_rt::nan::F64).xnan);
        let params = vec![("a".to_owned(), top), ("b".to_owned(), top)];
        let mut eg: EGraph<Fp, Facts> = EGraph::new(Facts { params });
        let mut add = |s: &str| eg.add_expr(&s.parse::<RecExpr<Fp>>().unwrap());
        let (prod, one, neg, neg_one) = (
            add("(* a b)"),
            add("(* (* a b) 1.0)"),
            add("(neg a)"),
            add("(* (neg a) 1.0)"),
        );
        let runner = egg::Runner::<Fp, Facts, ()>::new(Facts { params: vec![] })
            .with_egraph(eg)
            .with_iter_limit(3)
            .run(&rewrites());
        let eg = &runner.egraph;
        assert_eq!(eg.find(prod), eg.find(one));
        assert_ne!(eg.find(neg), eg.find(neg_one));
    }

    #[test]
    fn pre_bounds_make_facts() {
        let f = Fact::param(1.0f64.next_up(), f64::MAX, true, false);
        assert!(f.positive() && !f.finite() && f.nonzero());
        let f = Fact::param(0.0, 1.0, true, true);
        assert!(f.finite() && f.nzero && !f.positive());
        let f = Fact::param(-f64::MAX, f64::MAX, false, false);
        assert!(f.nan && f.pinf && f.ninf);
        let rules = rewrites();
        assert_eq!(
            rules.len(),
            table()
                .iter()
                .map(|r| 1 + usize::from(r.both))
                .sum::<usize>()
        );
    }
}
