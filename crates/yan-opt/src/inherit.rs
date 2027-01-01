//! 8.5 rule 5: the `requires` and `ensures` of a trait's method belong to the trait, so every
//! impl of it holds them, called by name, through a bound or through `dyn`. An impl's method
//! carries them here, before any backend sees the module, and each checks them as its own.
//!
//! An impl that states a `requires` of its own states a weaker one (E622, which the elaborator
//! reports), and it stands in place of the trait's. An `ensures` of its own is one more. It then
//! takes calls that the trait does not, and the trait's `ensures` says nothing of those: each
//! becomes a call of a function that checks it where the trait's `requires` held on entry.

use std::collections::HashMap;

use yan_core::ast::*;
use yan_core::subst;
use yan_diag::Span;

use crate::generated::Names;

/// What the name of a function that checks an owed `ensures` starts with.
const OWED: &str = "__owed_";

/// `m` with the clauses, or `None` when no impl takes one.
pub(crate) fn clauses(m: &Module) -> Option<Module> {
    let traits: HashMap<&Path, &Trait> = (m.items.iter())
        .filter_map(|it| match &it.kind {
            ItemKind::Trait(t) if t.sigs.iter().any(|f| f.contracts.iter().any(is_clause)) => {
                Some((&t.path, t))
            }
            _ => None,
        })
        .collect();
    if traits.is_empty() {
        return None;
    }
    let mut out = m.clone();
    let mut names = None;
    let mut made = Vec::new();
    let mut changed = false;
    for it in &mut out.items {
        let ItemKind::Impl(i) = &mut it.kind else {
            continue;
        };
        let Some(t) = traits.get(&i.trait_.path) else {
            continue;
        };
        let env = yan_check::impl_env(i, t);
        for f in &mut i.fns {
            let Some(sig) = t.sigs.iter().find(|s| s.path == f.path) else {
                continue;
            };
            let mut take = Take {
                module: &t.path[..t.path.len() - 1],
                outer: &i.tparams,
                env: own(&env, sig, f),
                names: names.get_or_insert_with(|| Names::new(m)),
                made: &mut made,
            };
            changed |= take.method(f, sig);
        }
    }
    out.items.extend(made);
    changed.then_some(out)
}

fn is_clause(c: &Contract) -> bool {
    matches!(c, Contract::Requires(_) | Contract::Ensures(_))
}

/// The argument that is type parameter `p`.
fn arg(p: &TParam) -> TArg {
    TArg::Type(named(&p.name))
}

fn named(n: &str) -> Type {
    Type::Named(Named {
        path: vec![n.to_owned()],
        args: Vec::new(),
    })
}

/// `env` with the type parameters of `sig` as `f` names them.
fn own(env: &subst::Env, sig: &FnDef, f: &FnDef) -> subst::Env {
    let mut env = env.clone();
    env.extend((sig.tparams.iter().zip(&f.tparams)).map(|(s, p)| (s.name.clone(), arg(p))));
    env
}

/// One impl's method taking its trait's clauses.
struct Take<'a> {
    /// The trait's module, which the clauses are written in.
    module: &'a [Name],
    /// The impl's type parameters.
    outer: &'a [TParam],
    env: subst::Env,
    names: &'a mut Names,
    made: &'a mut Vec<Item>,
}

impl Take<'_> {
    /// Adds to `f` the clauses of `sig`, after its own, whose positions stay. Whether it took one.
    fn method(&mut self, f: &mut FnDef, sig: &FnDef) -> bool {
        let owed = |c: &Contract| matches!(c, Contract::Ensures(Expr::Call(c)) if c.path.last().is_some_and(|n| n.starts_with(OWED)));
        if f.contracts.iter().any(owed) {
            return false;
        }
        let mut held = yan_check::on_entry(f, sig);
        held.iter_mut().for_each(|e| self.typed(e));
        let weaker = (f.contracts.iter()).any(|c| matches!(c, Contract::Requires(_)));
        let mut added = Vec::new();
        for c in &sig.contracts {
            let c = match c {
                Contract::Requires(e) if !weaker => Contract::Requires(self.at_own_types(e)),
                Contract::Ensures(e) => Contract::Ensures(self.at_own_types(e)),
                _ => continue,
            };
            if f.contracts.contains(&c) {
                continue;
            }
            added.push(match c {
                Contract::Ensures(e) if !held.is_empty() => {
                    Contract::Ensures(self.owed(f, &held, e))
                }
                c => c,
            });
        }
        let at = (f.contracts.iter())
            .rposition(is_clause)
            .map_or(0, |k| k + 1);
        let took = !added.is_empty();
        f.contracts.splice(at..at, added);
        took
    }

    fn at_own_types(&self, e: &Expr) -> Expr {
        let mut e = e.clone();
        self.typed(&mut e);
        e
    }

    fn typed(&self, e: &mut Expr) {
        if let Expr::Call(c) = e {
            subst::targs(&mut c.targs, &self.env, &mut |_| {});
        }
    }

    /// The call, in an `ensures` of `f`, of a function that gives `post` where every one of
    /// `held` is true, and else true.
    fn owed(&mut self, f: &FnDef, held: &[Expr], post: Expr) -> Expr {
        let at = match &post {
            Expr::Call(c) => c.span,
            Expr::Atom(a) => a.span(),
        };
        let mut params: Vec<Param> = Vec::new();
        let mut args = Vec::new();
        for (n, cap) in held.iter().chain([&post]).flat_map(read) {
            if params.iter().any(|p| name(p) == &n) {
                continue;
            }
            let Some(p) = self.value(f, &n) else {
                continue;
            };
            args.push(match cap {
                true => Arg::Cap(n, at),
                false => Arg::Value(Conv::Let, Atom::Name(n, at), at),
            });
            params.push(p);
        }
        let stmt = |kind| Stmt { kind, span: at };
        let mut stmts = Vec::new();
        for e in held {
            let c = self.names.fresh("__held_", 1);
            stmts.push(stmt(bind(&c, e.clone(), at)));
            stmts.push(stmt(StmtKind::If {
                cond: Atom::Name(c, at),
                then: Block { stmts: Vec::new() },
                els: Some(Block {
                    stmts: vec![stmt(StmtKind::Ret(Atom::Lit(Literal::Bool(true), at)))],
                }),
            }));
        }
        let r = self.names.fresh("__held_", 1);
        stmts.push(stmt(bind(&r, post, at)));
        stmts.push(stmt(StmtKind::Ret(Atom::Name(r, at))));
        let mut path = self.module.to_vec();
        path.push(self.names.fresh(OWED, 1));
        let tparams: Vec<TParam> = self.outer.iter().chain(&f.tparams).cloned().collect();
        let call = Call {
            path: path.clone(),
            span: at,
            targs: tparams.iter().map(arg).collect(),
            args,
        };
        self.made.push(Item {
            attrs: Vec::new(),
            kind: ItemKind::Fn(FnDef {
                vis: Vis::Private,
                is_unsafe: false,
                path,
                name_span: at,
                tparams,
                params,
                ret: named("bool"),
                from: Vec::new(),
                fail: None,
                contracts: Vec::new(),
                body: Some(Block { stmts }),
            }),
            span: at,
        });
        Expr::Call(call)
    }

    /// What `n` is in an `ensures` of `f`, as a parameter: one of `f`'s, its snapshot `old_p`, or
    /// `out`. `None` for a function.
    fn value(&self, f: &FnDef, n: &Name) -> Option<Param> {
        let of = |n: &str| f.params.iter().find(|p| name(p) == n);
        let mut ty = match of(n).or_else(|| of(n.strip_prefix("old_")?)) {
            Some(p @ Param::Cap { .. }) => return Some(p.clone()),
            Some(Param::Value { ty, .. }) => ty.clone(),
            None if n == "out" => f.ret.clone(),
            None => return None,
        };
        subst::ty(&mut ty, &self.env, &mut |_| {});
        Some(Param::Value {
            comptime: false,
            conv: Conv::Let,
            name: n.clone(),
            ty,
        })
    }
}

fn name(p: &Param) -> &Name {
    match p {
        Param::Value { name, .. } | Param::Cap { name, .. } => name,
    }
}

fn bind(n: &Name, e: Expr, at: Span) -> StmtKind {
    StmtKind::Let {
        mutable: false,
        pat: Pat::Bind(n.clone()),
        pat_span: at,
        ty: named("bool"),
        rhs: match e {
            Expr::Atom(a) => Rhs::Atom(a),
            Expr::Call(c) => Rhs::Call(c),
        },
        rhs_span: at,
    }
}

/// Each name that a clause reads, and whether it is a capability.
fn read(e: &Expr) -> Vec<(Name, bool)> {
    match e {
        Expr::Atom(Atom::Name(n, _)) => vec![(n.clone(), false)],
        Expr::Atom(Atom::Lit(..)) => Vec::new(),
        Expr::Call(c) => {
            let callee = (c.path.len() == 1).then(|| (c.path[0].clone(), false));
            let args = c.args.iter().filter_map(|a| match a {
                Arg::Value(_, Atom::Name(n, _), _) => Some((n.clone(), false)),
                Arg::Cap(n, _) => Some((n.clone(), true)),
                _ => None,
            });
            callee.into_iter().chain(args).collect()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SRC: &str = "module t

trait Keep[T: Type] {
    fn keep(let self: Self, let x: T) -> bool
        requires t.fine[Self, T](let self, let x)
        ensures t.same[T](let x, let out)
}

record A { k: i64 }

record B { k: i64 }

fn fine[S: Type, T: Type](let s: S, let x: T) -> bool {
    ret true
}

fn same[T: Type](let x: T, let b: bool) -> bool {
    ret b
}

impl Keep[Str] for A {
    fn keep(let self: A, let x: Str) -> bool {
        ret true
    }
}

impl Keep[i64] for B {
    fn keep(let self: B, let x: i64) -> bool
        requires true
    {
        ret true
    }
}
";

    /// The clauses of each impl's method, as Yan Core text.
    fn stated(m: &Module) -> Vec<Vec<String>> {
        (m.items.iter())
            .filter_map(|it| match &it.kind {
                ItemKind::Impl(i) => Some(&i.fns[0]),
                _ => None,
            })
            .map(|f| f.contracts.iter().map(|c| format!("{c:?}")).collect())
            .collect()
    }

    #[test]
    fn an_impl_takes_the_clauses_at_its_own_types_and_once() {
        let (m, d) = yan_core::parse("t.yir", SRC);
        assert!(d.is_empty(), "{d:?}");
        let m = clauses(&m.expect("parses")).expect("takes some");
        let got = stated(&m);
        assert_eq!(got[0].len(), 2, "{got:?}");
        assert!(
            got[0][0].contains("Str") && got[0][0].contains("\"A\""),
            "{got:?}"
        );
        assert!(!got[0][0].contains("Self"), "{got:?}");
        // `B` states a `requires` of its own, which stands in place of the trait's, and owes the
        // trait's `ensures` where the trait's `requires` held.
        assert_eq!(got[1].len(), 2, "{got:?}");
        assert!(
            got[1][1].starts_with("Ensures") && got[1][1].contains("__owed_1"),
            "{got:?}"
        );
        assert!(clauses(&m).is_none(), "a second pass adds nothing");
        let text = yan_core::print(&m);
        assert!(
            text.contains("fn t.__owed_1(") || text.contains("fn __owed_1("),
            "{text}"
        );
    }
}
