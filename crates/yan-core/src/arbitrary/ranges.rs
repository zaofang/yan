//! The integers a refinement predicate may hold for (8.6), read from its comparisons with
//! constants, so a property test draws inside them (RFC 0131 D4). The reading is wide where the
//! predicate is anything else, such as `value % 2 == 0`: the set it gives holds every integer
//! the predicate does, and the generator still checks each one it draws.

use std::collections::HashMap;

use crate::ast::{
    Atom, Block, Call, Expr, FnDef, ItemKind, Literal, Module, Name, Param, Rhs, StmtKind,
};

/// Inclusive ranges, ascending and apart.
type Set = Vec<(i128, i128)>;

/// The most ranges a generator picks from; a predicate of more is read as their hull.
const MAX_RANGES: usize = 8;

/// The integers in `all` for which a condition may hold, and those for which it may fail.
#[derive(Clone)]
struct Cond {
    holds: Set,
    fails: Set,
}

/// The ranges inside `all` of the integers `value` that `pred` may hold for, the one nearest
/// zero first; `all` alone where `pred` says nothing of them.
pub(super) fn of(m: &Module, value: &str, pred: &Expr, all: (i128, i128)) -> Set {
    let mut r = Reader {
        m,
        all,
        depth: 0,
        joins: HashMap::new(),
    };
    let env = HashMap::from([(value.into(), Term::Value)]);
    let mut set = match r.expr(pred, &env) {
        Some(c) => c.holds,
        None => vec![all],
    };
    if set.len() > MAX_RANGES {
        set = vec![(set[0].0, set[set.len() - 1].1)];
    }
    // `i` ranges hold zero or lie on one side of it.
    let away = |&(lo, hi): &(i128, i128)| match (lo > 0, hi < 0) {
        (true, _) => lo.unsigned_abs(),
        (_, true) => hi.unsigned_abs(),
        _ => 0,
    };
    set.sort_by_key(|r| (away(r), r.0 < 0));
    set
}

/// What a name of the predicate stands for.
#[derive(Clone)]
enum Term {
    Value,
    Const(i128),
    Cond(Cond),
}

type Env = HashMap<Name, Term>;

struct Reader<'m> {
    m: &'m Module,
    all: (i128, i128),
    depth: usize,
    joins: HashMap<Name, (&'m [Param], &'m Block, Env)>,
}

fn meet(a: &Set, b: &Set) -> Set {
    let mut out = Vec::new();
    for &(al, ah) in a {
        for &(bl, bh) in b {
            let (lo, hi) = (al.max(bl), ah.min(bh));
            if lo <= hi {
                out.push((lo, hi));
            }
        }
    }
    out
}

fn join(mut a: Set, b: Set) -> Set {
    a.extend(b);
    a.sort_unstable();
    let mut out: Set = Vec::new();
    for (lo, hi) in a {
        match out.last_mut() {
            Some((_, h)) if lo <= h.saturating_add(1) => *h = (*h).max(hi),
            _ => out.push((lo, hi)),
        }
    }
    out
}

impl<'m> Reader<'m> {
    /// The integers from `lo` to `hi` inside `all`.
    fn range(&self, lo: Option<i128>, hi: Option<i128>) -> Set {
        match (lo, hi) {
            (Some(lo), Some(hi)) => meet(&vec![(lo, hi)], &vec![self.all]),
            _ => Vec::new(),
        }
    }

    /// `value op k`, `op` of `eq`, `ne`, `lt`, `le`, `gt` and `ge`.
    fn compare(&self, op: &str, k: i128) -> Option<Cond> {
        let (min, max) = (Some(i128::MIN), Some(i128::MAX));
        let below = self.range(min, k.checked_sub(1));
        let above = self.range(k.checked_add(1), max);
        let (at_most, at_least) = (self.range(min, Some(k)), self.range(Some(k), max));
        let (holds, fails) = match op {
            "eq" => (self.range(Some(k), Some(k)), join(below, above)),
            "ne" => (join(below, above), self.range(Some(k), Some(k))),
            "lt" => (below, at_least),
            "ge" => (at_least, below),
            "le" => (at_most, above),
            "gt" => (above, at_most),
            _ => return None,
        };
        Some(Cond { holds, fails })
    }

    fn atom(&self, a: &Atom, env: &Env) -> Option<Term> {
        let all = || vec![self.all];
        Some(match a {
            Atom::Name(n, _) => env.get(n)?.clone(),
            Atom::Lit(Literal::Int(t), _) => {
                let (neg, n) = crate::ast::int_parts(t)?;
                let n = i128::try_from(n).ok()?;
                Term::Const(if neg { -n } else { n })
            }
            Atom::Lit(Literal::Bool(true), _) => Term::Cond(Cond {
                holds: all(),
                fails: Vec::new(),
            }),
            Atom::Lit(Literal::Bool(false), _) => Term::Cond(Cond {
                holds: Vec::new(),
                fails: all(),
            }),
            _ => return None,
        })
    }

    fn call(&mut self, c: &Call, env: &Env) -> Option<Term> {
        let args: Option<Vec<Term>> = (c.args.iter())
            .map(|a| match a {
                crate::ast::Arg::Value(_, a, _) => self.atom(a, env),
                _ => None,
            })
            .collect();
        let args = args?;
        let [f] = c.path.as_slice() else { return None };
        if let ("not_bool", [Term::Cond(a)]) = (f.as_str(), args.as_slice()) {
            return Some(Term::Cond(Cond {
                holds: a.fails.clone(),
                fails: a.holds.clone(),
            }));
        }
        if let Some((op, _)) = f.split_once('_') {
            let flipped = match op {
                "lt" => "gt",
                "le" => "ge",
                "gt" => "lt",
                "ge" => "le",
                op => op,
            };
            let c = match args.as_slice() {
                [Term::Value, Term::Const(k)] => self.compare(op, *k),
                [Term::Const(k), Term::Value] => self.compare(flipped, *k),
                _ => None,
            };
            if let Some(c) = c {
                return Some(Term::Cond(c));
            }
        }
        self.inside(f, args)
    }

    /// A call of the module's function `f`.
    fn inside(&mut self, f: &str, args: Vec<Term>) -> Option<Term> {
        let m = self.m;
        let def: &'m FnDef = m.items.iter().find_map(|it| match &it.kind {
            ItemKind::Fn(d) if d.path.len() == 1 && d.path[0] == f => Some(d),
            _ => None,
        })?;
        if self.depth == 4 || def.params.len() != args.len() || !def.tparams.is_empty() {
            return None;
        }
        self.depth += 1;
        let joins = std::mem::take(&mut self.joins);
        let env = (def.params.iter().zip(args))
            .filter_map(|(p, a)| match p {
                Param::Value { name, .. } => Some((name.clone(), a)),
                Param::Cap { .. } => None,
            })
            .collect();
        let c = self.block(def.body.as_ref()?, env);
        self.joins = joins;
        self.depth -= 1;
        c.map(Term::Cond)
    }

    fn expr(&mut self, e: &Expr, env: &Env) -> Option<Cond> {
        let t = match e {
            Expr::Atom(a) => self.atom(a, env),
            Expr::Call(c) => self.call(c, env),
        };
        match t? {
            Term::Cond(c) => Some(c),
            _ => None,
        }
    }

    /// What the body `b` returns.
    fn block(&mut self, b: &'m Block, mut env: Env) -> Option<Cond> {
        let wide = Cond {
            holds: vec![self.all],
            fails: vec![self.all],
        };
        for s in &b.stmts {
            match &s.kind {
                StmtKind::Let { pat, rhs, .. } => {
                    let crate::ast::Pat::Bind(n) = pat else {
                        continue;
                    };
                    let t = match rhs {
                        Rhs::Call(c) => self.call(c, &env),
                        Rhs::Atom(a) => self.atom(a, &env),
                        _ => None,
                    };
                    match t {
                        Some(t) => env.insert(n.clone(), t),
                        None => env.remove(n),
                    };
                }
                StmtKind::Jp { name, params, body } => {
                    self.joins.insert(name.clone(), (params, body, env.clone()));
                }
                StmtKind::If { cond, then, els } => {
                    let c = match self.atom(cond, &env) {
                        Some(Term::Cond(c)) => c,
                        _ => wide.clone(),
                    };
                    let t = self.block(then, env.clone())?;
                    let e = self.block(els.as_ref()?, env)?;
                    return Some(Cond {
                        holds: join(meet(&c.holds, &t.holds), meet(&c.fails, &e.holds)),
                        fails: join(meet(&c.holds, &t.fails), meet(&c.fails, &e.fails)),
                    });
                }
                StmtKind::Jump { name, args } => {
                    let (params, body, mut inner) = self.joins.get(name)?.clone();
                    for (p, a) in params.iter().zip(args) {
                        let Param::Value { name, .. } = p else {
                            return None;
                        };
                        match self.atom(a, &env) {
                            Some(t) => inner.insert(name.clone(), t),
                            None => inner.remove(name),
                        };
                    }
                    return self.block(body, inner);
                }
                StmtKind::Ret(a) => {
                    return Some(match self.atom(a, &env) {
                        Some(Term::Cond(c)) => c,
                        _ => wide,
                    });
                }
                _ => return None,
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The ranges of `value` in `all` that `fn p`, whose body is `body`, leaves.
    fn ranges(body: &str, all: (i128, i128)) -> Set {
        let src = format!("module t\n\nfn p(let value: i64) -> bool {{\n{body}\n}}\n");
        let (m, d) = crate::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        let (pred, d) = crate::parse(
            "t.yir",
            "module t\n\nrecord R { value: {value: i64 | p(let value)} }\n",
        );
        assert!(d.is_empty(), "{d:?}");
        let pred = pred.expect("parses").items.into_iter().find_map(|it| {
            let ItemKind::Record(mut r) = it.kind else {
                return None;
            };
            match r.fields.remove(0).ty {
                crate::ast::Type::Refined { pred, .. } => Some(pred),
                _ => None,
            }
        });
        of(
            &m.expect("parses"),
            "value",
            &pred.expect("a refined field"),
            all,
        )
    }

    const ALL: (i128, i128) = (i64::MIN as i128, i64::MAX as i128);

    #[test]
    fn comparisons_with_constants_give_ranges_nearest_zero_first() {
        // `value >= 10 and value < 20`, as a surface writes `and`.
        let both = "    let a: bool = ge_i64(let value, let 10)
    jp k(sink v: bool) {
        ret v
    }
    if a {
        let b: bool = gt_i64(let 20, let value)
        jump k(b)
    } else {
        jump k(false)
    }";
        assert_eq!(ranges(both, ALL), [(10, 19)]);
        // `value == -7 or value > 3`: -7 is farther from zero than 4.
        let either = "    let a: bool = eq_i64(let value, let -7)
    if a {
        ret true
    } else {
        let b: bool = gt_i64(let value, let 3)
        ret b
    }";
        assert_eq!(ranges(either, ALL), [(4, ALL.1), (-7, -7)]);
        // `not value != 5`.
        let not = "    let a: bool = ne_i64(let value, let 5)
    let b: bool = not_bool(let a)
    ret b";
        assert_eq!(ranges(not, ALL), [(5, 5)]);
        assert_eq!(ranges(not, (10, 20)), []);
    }

    #[test]
    fn what_is_no_comparison_leaves_every_integer_it_may_hold_for() {
        let even = "    let r: i64 = mod_i64(let value, let 2)
    let e: bool = eq_i64(let r, let 0)
    if e {
        let b: bool = le_i64(let value, let 100)
        ret b
    } else {
        ret false
    }";
        assert_eq!(ranges(even, ALL), [(ALL.0, 100)]);
        let called = "    let r: bool = q(let value)
    ret r";
        assert_eq!(ranges(called, ALL), [ALL]);
        // A statement the reader does not follow.
        let looped = "    loop 'a {
        break 'a
    }
    let b: bool = le_i64(let value, let 100)
    ret b";
        assert_eq!(ranges(looped, ALL), [ALL]);
    }

    #[test]
    fn many_ranges_are_read_as_their_hull() {
        let mut body = String::new();
        for k in 0..10 {
            body += &format!("    let a{k}: bool = eq_i64(let value, let {})\n", k * 10);
            body += &format!("    if a{k} {{\n ret true\n }} else {{\n");
        }
        body += "ret false\n";
        body += &"}\n".repeat(10);
        assert_eq!(ranges(&body, ALL), [(0, 90)]);
    }
}
