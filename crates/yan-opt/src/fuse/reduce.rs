//! Reductions of a comprehension that is only iterated: `len`, `extend`, `sum`, `min` and `max`.
//! Each takes every element, in order, and what it may do besides, such as the `overflow` of a
//! total, comes after the last of them. So the elements may have any effect, and the program does
//! what it did with the list.
//!
//! A sum is exact and checked once at the end (R382): an `i128` holds the total of any list of
//! integers of at most 64 bits. The sum of floats goes in the order of 9.3, which the runtime
//! knows over a list, so that one is still built (#5146).

use super::*;

pub(super) enum Reduce {
    Len,
    /// `extend` of this place.
    Into(Arg),
    /// `sum` at this integer type.
    Sum(Name),
    /// `min` or `max` at this scalar type, over the iterator made at this index.
    Best {
        iter: usize,
        max: bool,
        ty: Name,
    },
}

/// The reduction that the statement at `k` is of the list `c` of `t`, and where its result is
/// taken.
pub(super) fn of(f: &Fuse<'_>, b: &Block, k: usize, c: &Name, t: &Type) -> Option<(Reduce, usize)> {
    let of_c = |a: &Arg| matches!(a, Arg::Value(Conv::Let, Atom::Name(n, _), _) if n == c);
    if let StmtKind::Rhs(Rhs::Call(call)) = &b.stmts[k].kind {
        let [to, from] = call.args.as_slice() else {
            return None;
        };
        return (call.path.join(".") == "std.list.extend" && of_c(from))
            .then(|| (Reduce::Into(to.clone()), k));
    }
    let (r, Rhs::Call(call)) = let_of(&b.stmts[k])? else {
        return None;
    };
    let [a] = call.args.as_slice() else {
        return None;
    };
    if !of_c(a) {
        return None;
    }
    match call.path.join(".").as_str() {
        "std.list.len" => Some((Reduce::Len, k)),
        "sum" if f.fns.get("sum").is_some_and(is_sum) => {
            Some((Reduce::Sum(narrow(scalar(t)?)?), k))
        }
        "std.list.iter" => {
            let m = (k + 1..b.stmts.len()).find(|m| count(&b.stmts[*m], r) > 0)?;
            if b.stmts[m + 1..].iter().any(|s| count(s, r) > 0) {
                return None;
            }
            let (_, Rhs::Call(best)) = let_of(&b.stmts[m])? else {
                return None;
            };
            let max = match best.path.join(".").as_str() {
                "std.iter.ops.max_nonempty" => true,
                "std.iter.ops.min_nonempty" => false,
                _ => return None,
            };
            let [
                Arg::Value(_, Atom::Name(n, _), _),
                Arg::Value(_, Atom::Name(key, _), _),
            ] = best.args.as_slice()
            else {
                return None;
            };
            let ty = scalar(t)?.clone();
            let ordered = ty == "f64" || narrow(&ty).is_some();
            (n == r && key == "None" && ordered).then_some((Reduce::Best { iter: k, max, ty }, m))
        }
        _ => None,
    }
}

fn scalar(t: &Type) -> Option<&Name> {
    match t {
        Type::Named(Named { path, args }) if args.is_empty() => match path.as_slice() {
            [n] => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// `n` where it is an integer type of at most 64 bits.
fn narrow(n: &Name) -> Option<Name> {
    const INTS: [&str; 8] = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"];
    INTS.contains(&n.as_str()).then(|| n.clone())
}

/// Whether `d` is std's `sum`: that of the list's iterator.
fn is_sum(d: &FnDef) -> bool {
    let Some(Block { stmts }) = &d.body else {
        return false;
    };
    let calls: Vec<String> = (stmts.iter())
        .filter_map(|s| match let_of(s)?.1 {
            Rhs::Call(c) => Some(c.path.join(".")),
            _ => None,
        })
        .collect();
    stmts.len() == 3 && calls == ["std.list.iter", "std.iter.ops.sum"]
}

/// Whether `s` may leave the function.
fn leaves(s: &Stmt) -> bool {
    let here = match &s.kind {
        StmtKind::Ret(_) | StmtKind::Fail(_) | StmtKind::Become(_) | StmtKind::Yield(_) => true,
        StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
            matches!(rhs, Rhs::Propagate { .. })
        }
        _ => false,
    };
    here || (bindings::children(s).into_iter().flat_map(|b| &b.stmts)).any(leaves)
}

/// Writes statements at one place of the source.
struct Write {
    at: Span,
}

impl Write {
    fn stmt(&self, kind: StmtKind) -> Stmt {
        Stmt {
            kind,
            span: self.at,
        }
    }

    fn bind(&self, mutable: bool, n: &Name, ty: &str, rhs: Rhs) -> Stmt {
        self.stmt(StmtKind::Let {
            mutable,
            pat: Pat::Bind(n.clone()),
            pat_span: self.at,
            ty: named(ty),
            rhs,
            rhs_span: self.at,
        })
    }

    fn set(&self, n: &Name, rhs: Rhs) -> Stmt {
        self.stmt(StmtKind::Assign {
            place: whole(n, self.at),
            moved: Vec::new(),
            rhs,
            rhs_span: self.at,
        })
    }

    fn name(&self, n: &Name) -> Atom {
        Atom::Name(n.clone(), self.at)
    }

    fn int(&self, n: u32) -> Atom {
        Atom::Lit(Literal::Int(n.to_string()), self.at)
    }

    fn truth(&self, v: bool) -> Rhs {
        Rhs::Atom(Atom::Lit(Literal::Bool(v), self.at))
    }

    fn call(&self, path: &str, targs: &[&str], args: Vec<Atom>) -> Rhs {
        Rhs::Call(Call {
            path: path.split('.').map(str::to_owned).collect(),
            span: self.at,
            targs: targs.iter().map(|t| TArg::Type(named(t))).collect(),
            args: (args.into_iter())
                .map(|a| Arg::Value(Conv::Let, a, self.at))
                .collect(),
        })
    }
}

impl Fuse<'_> {
    /// Makes the list at `i` no more: the loop at `fill` reduces as it goes, and the result is
    /// there at `at`. False, with `b` as it was, where the loop cannot.
    pub(super) fn reduce(
        &mut self,
        b: &mut Block,
        (i, fill): (usize, usize),
        c: &Name,
        (how, at): (Reduce, usize),
        scope: &Scope,
    ) -> bool {
        let to_here = [b.stmts[at].clone()];
        if matches!(how, Reduce::Into(_))
            && (leaves(&b.stmts[fill]) || !self.apart(&b.stmts[fill], to_here.iter(), scope))
        {
            return false;
        }
        let StmtKind::Loop { body, .. } = &mut b.stmts[fill].kind else {
            unreachable!("the loop that was read")
        };
        let (v, span) = tail(body, c).expect("the append that was read");
        let w = Write { at: span };
        let total = self.fresh();
        let (start, each, result) = match &how {
            Reduce::Len => {
                let step = w.call("add_checked_i64", &[], vec![w.name(&total), w.int(1)]);
                (
                    vec![w.bind(true, &total, "i64", Rhs::Atom(w.int(0)))],
                    vec![w.set(&total, step)],
                    Some(Rhs::Atom(w.name(&total))),
                )
            }
            Reduce::Into(to) => {
                let Rhs::Call(mut append) = w.call("std.list.append", &[], Vec::new()) else {
                    unreachable!("a call")
                };
                let StmtKind::Rhs(Rhs::Call(extend)) = &b.stmts[at].kind else {
                    unreachable!("the call that was read")
                };
                append.targs.clone_from(&extend.targs);
                append.args = vec![to.clone(), Arg::Value(Conv::Sink, v, span)];
                (
                    Vec::new(),
                    vec![w.stmt(StmtKind::Rhs(Rhs::Call(append)))],
                    None,
                )
            }
            Reduce::Sum(ty) => {
                let wide = self.fresh();
                let widen = w.call(&format!("checked_as_{ty}_i128"), &[], vec![v]);
                let add = w.call("add_checked_i128", &[], vec![w.name(&total), w.name(&wide)]);
                (
                    vec![w.bind(true, &total, "i128", Rhs::Atom(w.int(0)))],
                    vec![w.bind(false, &wide, "i128", widen), w.set(&total, add)],
                    Some(w.call(&format!("checked_as_i128_{ty}"), &[], vec![w.name(&total)])),
                )
            }
            Reduce::Best { max, ty, .. } => {
                let (any, better) = (self.fresh(), self.fresh());
                let none = match ty.as_str() {
                    "f64" => Atom::Lit(Literal::Float("0.0".into()), span),
                    _ => w.int(0),
                };
                let op = if *max { "gt" } else { "lt" };
                // The first of equal extremes stays, in the order of `Ord` (7.7 for floats).
                let beats = if ty == "f64" {
                    let sign = self.fresh();
                    let cmp = vec![v.clone(), w.name(&total)];
                    vec![
                        w.bind(
                            false,
                            &sign,
                            "i64",
                            w.call("std.prelude.total_cmp", &[ty], cmp),
                        ),
                        w.set(
                            &better,
                            w.call(&format!("{op}_i64"), &[], vec![w.name(&sign), w.int(0)]),
                        ),
                    ]
                } else {
                    let cmp = vec![v.clone(), w.name(&total)];
                    vec![w.set(&better, w.call(&format!("{op}_{ty}"), &[], cmp))]
                };
                let block = |stmts| Block { stmts };
                let each = vec![
                    w.bind(true, &better, "bool", w.truth(true)),
                    w.stmt(StmtKind::If {
                        cond: w.name(&any),
                        then: block(beats),
                        els: None,
                    }),
                    w.stmt(StmtKind::If {
                        cond: w.name(&better),
                        then: block(vec![
                            w.set(&total, Rhs::Atom(v)),
                            w.set(&any, w.truth(true)),
                        ]),
                        els: None,
                    }),
                ];
                let start = vec![
                    w.bind(true, &total, ty, Rhs::Atom(none)),
                    w.bind(true, &any, "bool", w.truth(false)),
                ];
                (start, each, Some(Rhs::Atom(w.name(&total))))
            }
        };
        // With no element, `min` and `max` panic as they do over the empty list.
        let empty = match &how {
            Reduce::Best { iter, .. } => {
                let n = start.len();
                let any = match let_of(&start[n - 1]) {
                    Some((n, _)) => n.clone(),
                    None => unreachable!("`start` ends with it"),
                };
                let stmts = vec![
                    b.stmts[i].clone(),
                    b.stmts[*iter].clone(),
                    b.stmts[at].clone(),
                ];
                let none = Block { stmts: Vec::new() };
                Some(w.stmt(StmtKind::If {
                    cond: w.name(&any),
                    then: none,
                    els: Some(Block { stmts }),
                }))
            }
            _ => None,
        };
        let StmtKind::Loop { body, .. } = &mut b.stmts[fill].kind else {
            unreachable!("the loop that was read")
        };
        put(body, c, each);
        match result {
            Some(r) => {
                let StmtKind::Let { rhs, .. } = &mut b.stmts[at].kind else {
                    unreachable!("the call that was read")
                };
                *rhs = r;
                if let Some(s) = empty {
                    b.stmts.insert(at, s);
                }
            }
            None => drop(b.stmts.remove(at)),
        }
        if let Reduce::Best { iter, .. } = how {
            b.stmts.remove(iter);
        }
        b.stmts.splice(i..=i, start);
        true
    }
}
