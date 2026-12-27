//! Fail-transparent closures (4.6): a closure literal bound at a function type without `fail`
//! fails with its own `fail` type, or, when it has none and its body fails or propagates, with
//! the `fail` type of the function around it. Each function it is passed to
//! is instantiated with that parameter failing: the instance has `fail E`, calls the parameter
//! with `?` and is itself called with `?`. The instance fails with the function's own members
//! and `E`'s, which a `?` call needs its caller to admit and a `try` call takes as its `Err`
//! type. Instances are keyed by the function types of their
//! function-valued parameters, so `apply[Fn(let i64) -> i64 fail Bad]` names one. A `become` that
//! passes a failing parameter on reaches the instance as a tail call.

use std::collections::{HashMap, HashSet};

use yan_core::ast::*;
use yan_core::failing::{body_fail, call_fail_type, raises, transparent};
use yan_core::type_text;

use crate::Error;

/// The failing function values in scope, to their `fail` type.
type Failing = HashMap<Name, Type>;

pub fn instantiate(file: &str, m: &Module) -> Result<Module, Error> {
    instantiate_with_budget(file, m, yan_core::budget::Work::new(1_000_000))
}

fn instantiate_with_budget(
    file: &str,
    m: &Module,
    work: yan_core::budget::Work,
) -> Result<Module, Error> {
    let by_key = m
        .items
        .iter()
        .enumerate()
        .filter_map(|(i, it)| match &it.kind {
            ItemKind::Fn(f) if f.body.is_some() => Some((key(&f.path, &[]), i)),
            ItemKind::Inst(inst) => Some((key(&inst.def.path, &inst.args), i)),
            _ => None,
        })
        .collect();
    let mut p = Pass {
        file,
        m,
        by_key,
        made: HashSet::new(),
        todo: Vec::new(),
        budget: crate::budget::Instances::new(),
        work,
    };
    let mut items = Vec::with_capacity(m.items.len());
    for it in &m.items {
        let mut it = it.clone();
        match &mut it.kind {
            ItemKind::Fn(f) | ItemKind::Gen(f) | ItemKind::Inst(Inst { def: f, .. }) => {
                p.func(f, Failing::new())?
            }
            ItemKind::Impl(i) => {
                for f in &mut i.fns {
                    p.func(f, Failing::new())?;
                }
            }
            ItemKind::Test(t) => Walk::new(&mut p, None, Failing::new()).block(&mut t.body)?,
            _ => {}
        }
        items.push(it);
    }
    // Walking an instance can ask for more.
    while let Some((mut it, failing)) = p.todo.pop() {
        let ItemKind::Inst(inst) = &mut it.kind else {
            unreachable!("only instances are queued")
        };
        p.func(&mut inst.def, failing)?;
        items.push(it);
    }
    Ok(Module {
        header: m.header.clone(),
        path: m.path.clone(),
        items,
    })
}

fn key(path: &[String], args: &[TArg]) -> String {
    let args: Vec<String> = args
        .iter()
        .map(|a| match a {
            TArg::Type(t) => type_text(t),
            TArg::Nat(n) => n.clone(),
        })
        .collect();
    format!("{}[{}]", path.join("."), args.join(", "))
}

fn unsupported<T>(what: impl Into<String>) -> Result<T, Error> {
    Err(Error::Unsupported(what.into()))
}

struct Pass<'a> {
    file: &'a str,
    m: &'a Module,
    by_key: HashMap<String, usize>,
    made: HashSet<String>,
    /// Instances not walked yet, with their failing parameters.
    todo: Vec<(Item, Failing)>,
    budget: crate::budget::Instances,
    work: yan_core::budget::Work,
}

impl Pass<'_> {
    fn func(&mut self, f: &mut FnDef, failing: Failing) -> Result<(), Error> {
        match &mut f.body {
            Some(b) => Walk::new(self, f.fail.clone(), failing).block(b),
            None => Ok(()),
        }
    }

    /// The type arguments that name the instance of `call`'s callee whose parameters at `at`
    /// fail with `e`. A `?` call passes its function's `fail` type as `admit`.
    fn request(
        &mut self,
        call: &Call,
        at: &[usize],
        e: &Type,
        admit: Option<&Type>,
    ) -> Result<Vec<TArg>, Error> {
        let name = call.path.join(".");
        let Some(&ix) = self.by_key.get(&key(&call.path, &call.targs)) else {
            return unsupported(format!("a failing closure passed to `{name}`"));
        };
        let it = &self.m.items[ix];
        let (f, args) = match &it.kind {
            ItemKind::Fn(f) => (f, &[][..]),
            ItemKind::Inst(i) => (&i.def, &i.args[..]),
            _ => unreachable!("`by_key` holds fns and instances"),
        };
        let limit = || {
            crate::budget_error(
                self.file,
                it.span,
                &format!(
                    "closure failure specialization of `{name}` exceeding its instance, node or work budget"
                ),
            )
        };
        let nodes = crate::budget::fn_nodes(f)
            .saturating_add(crate::budget::arg_nodes(args))
            .saturating_add(
                crate::budget::type_nodes(e).saturating_mul(at.len().saturating_add(1)),
            );
        if !self.work.charge(nodes) {
            return Err(limit());
        }
        let mut args = args.to_vec();
        let mut params = f.params.clone();
        let mut failing = Failing::new();
        for &i in at {
            let Some(Param::Value {
                conv: Conv::Let,
                name: p,
                ty: Type::Fn(ft),
                ..
            }) = params.get_mut(i)
            else {
                return unsupported(format!("a failing closure passed to `{name}` by `sink`"));
            };
            ft.fail = Some(Box::new(e.clone()));
            failing.insert(p.clone(), e.clone());
        }
        let fail = call_fail_type(f.fail.as_ref(), e);
        if let (Some(own), Some(t)) = (admit, &f.fail)
            && !admits(own, &fail)
        {
            return unsupported(format!(
                "a closure failing with `{}` passed to `{name}`, which fails with `{}`",
                type_text(e),
                type_text(t)
            ));
        }
        args.extend(params.iter().filter_map(|p| match p {
            Param::Value {
                ty: ty @ Type::Fn(_),
                ..
            } => Some(TArg::Type(ty.clone())),
            _ => None,
        }));
        let key = key(&f.path, &args);
        if !self.made.contains(&key) {
            if !self.budget.admit(nodes) {
                return Err(limit());
            }
            self.made.insert(key);
            let def = FnDef {
                params,
                fail: Some(fail),
                ..f.clone()
            };
            let item = Item {
                attrs: it.attrs.clone(),
                kind: ItemKind::Inst(Inst {
                    args: args.clone(),
                    def,
                }),
                span: it.span,
            };
            self.todo.push((item, failing));
        }
        Ok(args)
    }
}

/// Whether every member of the `fail` type `inner` is a member of `outer`, so a function that
/// failed with `inner` can fail with `outer` instead.
fn admits(outer: &Type, inner: &Type) -> bool {
    fn members(t: &Type) -> Vec<String> {
        match t {
            Type::Union(ts) => ts.iter().map(type_text).collect(),
            t => vec![type_text(t)],
        }
    }
    let outer = members(outer);
    members(inner).iter().all(|t| outer.contains(t))
}

struct Walk<'p, 'a> {
    pass: &'p mut Pass<'a>,
    /// The `fail` type of the function or closure around the statements walked.
    fail: Option<Type>,
    failing: Failing,
}

impl<'p, 'a> Walk<'p, 'a> {
    fn new(pass: &'p mut Pass<'a>, fail: Option<Type>, failing: Failing) -> Self {
        Walk {
            pass,
            fail,
            failing,
        }
    }

    fn block(&mut self, b: &mut Block) -> Result<(), Error> {
        let outer = self.failing.clone();
        let r = b.stmts.iter_mut().try_for_each(|s| self.stmt(s));
        self.failing = outer;
        r
    }

    fn stmt(&mut self, s: &mut Stmt) -> Result<(), Error> {
        match &mut s.kind {
            StmtKind::Let {
                pat,
                ty,
                rhs: Rhs::Closure(c),
                ..
            } => {
                let made = self.closure(ty, c)?;
                match (pat, ty, made) {
                    (Pat::Bind(n), _, None) => {
                        self.failing.remove(n);
                    }
                    (Pat::Bind(n), Type::Fn(ft), Some(e)) => {
                        ft.fail = Some(Box::new(e.clone()));
                        self.failing.insert(n.clone(), e);
                    }
                    (_, _, None) => {}
                    (_, _, Some(_)) => return unsupported("a failing closure bound by a pattern"),
                }
            }
            StmtKind::Let { pat, rhs, .. } => {
                self.rhs(rhs)?;
                if let Pat::Bind(n) = pat {
                    self.failing.remove(n);
                }
            }
            StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => self.rhs(rhs)?,
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                self.block(then)?;
                if let Some(b) = els {
                    self.block(b)?;
                }
            }
            StmtKind::Match { arms, .. } => {
                for (_, b) in arms {
                    self.block(b)?;
                }
            }
            StmtKind::Par { blocks, .. } => {
                for b in blocks {
                    self.block(b)?;
                }
            }
            StmtKind::Loop { body, .. }
            | StmtKind::Jp { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::ComptimeFor { body, .. }
            | StmtKind::Unsafe(body) => self.block(body)?,
            StmtKind::Ret(a) | StmtKind::Fail(a) | StmtKind::Yield(a) => self.stays(a)?,
            StmtKind::Break { value: Some(a), .. } => self.stays(a)?,
            StmtKind::Jump { args, .. } => args.iter().try_for_each(|a| self.stays(a))?,
            StmtKind::Become(c) => self.tail(c)?,
            _ => {}
        }
        Ok(())
    }

    /// Walks the body of `c`, bound at the type `ty`. What it fails with when it is
    /// fail-transparent is returned. A closure that raises and writes no `fail` gets the one its
    /// body raises into (R1544): the `fail` type around it, or that of the function type it is
    /// bound at (R1506).
    fn closure(&mut self, ty: &Type, c: &mut Closure) -> Result<Option<Type>, Error> {
        let inner = body_fail(Some(ty), c, self.fail.as_ref());
        if c.fail.is_none() && raises(&c.body) {
            // `yan check` reports such a raise (E310, R1543).
            if inner.is_none() {
                return unsupported("a failing closure in a function without `fail`");
            }
            c.fail = inner;
        }
        let made = transparent(ty, c, self.fail.as_ref());
        self.body(c)?;
        Ok(made)
    }

    fn body(&mut self, c: &mut Closure) -> Result<(), Error> {
        let around = self.fail.clone();
        if c.fail.is_some() {
            self.fail = c.fail.clone();
        }
        let r = self.block(&mut c.body);
        self.fail = around;
        r
    }

    fn rhs(&mut self, r: &mut Rhs) -> Result<(), Error> {
        match r {
            Rhs::Call(c) => {
                if self.call(c, true)? {
                    if self.fail.is_none() {
                        return unsupported(format!(
                            "the failure of `{}`, which calls a failing closure, is not handled \
                             in a function without `fail`",
                            c.path.join(".")
                        ));
                    }
                    let Rhs::Call(call) = std::mem::replace(r, Rhs::Atom(unit())) else {
                        unreachable!("matched above")
                    };
                    *r = Rhs::Propagate {
                        call,
                        via: None,
                        drops: Vec::new(),
                    };
                }
            }
            Rhs::Propagate { call, .. } => {
                self.call(call, true)?;
            }
            // A `try` of the closure itself needs no rewrite: its `let` is typed `fail` by now.
            Rhs::Try(c) => {
                self.call(c, false)?;
            }
            Rhs::Closure(c) => {
                if c.fail.is_none() && raises(&c.body) {
                    return unsupported(if self.fail.is_some() {
                        "a failing closure that is not bound by `let`"
                    } else {
                        "a failing closure in a function without `fail`"
                    });
                }
                self.body(c)?;
            }
            Rhs::Atom(a) => self.stays(a)?,
            Rhs::Ctor(Ctor::Named { fields, .. }) => {
                fields.iter().try_for_each(|(_, a)| self.stays(a))?
            }
            Rhs::Ctor(Ctor::Tuple(xs)) => xs.iter().try_for_each(|a| self.stays(a))?,
            Rhs::Proj(p)
            | Rhs::Copy(p)
            | Rhs::Move(p)
            | Rhs::Dyn { place: p, .. }
            | Rhs::Widen { place: p, .. } => self.stays_name(&p.root)?,
            Rhs::Rest { .. } => {}
        }
        Ok(())
    }

    /// Rewrites a call that calls or passes a failing function value; whether it fails now.
    /// `propagates` is false for a `try` call, whose caller need not admit the failure.
    fn call(&mut self, c: &mut Call, propagates: bool) -> Result<bool, Error> {
        if let [n] = c.path.as_slice()
            && self.failing.contains_key(n)
        {
            for a in &c.args {
                if let Arg::Value(_, a, _) = a {
                    self.stays(a)?;
                }
            }
            return Ok(true);
        }
        self.pass_on(c, propagates)
    }

    /// Points a call that passes failing function values at its instance; whether it passes
    /// any.
    fn pass_on(&mut self, c: &mut Call, propagates: bool) -> Result<bool, Error> {
        let mut at = Vec::new();
        let mut e: Option<&Type> = None;
        for (i, a) in c.args.iter().enumerate() {
            let Arg::Value(_, Atom::Name(n, _), _) = a else {
                continue;
            };
            let Some(t) = self.failing.get(n) else {
                continue;
            };
            if e.is_some_and(|e| type_text(e) != type_text(t)) {
                return unsupported(format!(
                    "closures with different `fail` types passed to `{}`",
                    c.path.join(".")
                ));
            }
            e = Some(t);
            at.push(i);
        }
        let Some(e) = e.cloned() else {
            return Ok(false);
        };
        let admit = if propagates { self.fail.clone() } else { None };
        c.targs = self.pass.request(c, &at, &e, admit.as_ref())?;
        Ok(true)
    }

    /// `become c`: the instance `c` reaches fails with its closure's type, which is the tail call's
    /// own failure when the function around fails with that type too.
    fn tail(&mut self, c: &mut Call) -> Result<(), Error> {
        let around = self.fail.as_ref().map(type_text);
        if let [n] = c.path.as_slice()
            && let Some(t) = self.failing.get(n)
        {
            // Its failure leaves as this function's own, so the tail call stays.
            if Some(type_text(t)) != around {
                return unsupported(
                    "a failing closure called by `become` from a function with another `fail` type",
                );
            }
            return c.args.iter().try_for_each(|a| match a {
                Arg::Value(_, a, _) => self.stays(a),
                _ => Ok(()),
            });
        }
        let other = c.args.iter().any(|a| {
            matches!(a, Arg::Value(_, Atom::Name(n, _), _)
                if self.failing.get(n).is_some_and(|t| Some(type_text(t)) != around))
        });
        if other {
            return unsupported(format!(
                "a failing closure passed by `become` to `{}` from a function with another `fail` type",
                c.path.join(".")
            ));
        }
        self.call(c, true)?;
        Ok(())
    }

    /// A failing function value may only be called or passed on by `let`.
    fn stays(&self, a: &Atom) -> Result<(), Error> {
        match a {
            Atom::Name(n, _) => self.stays_name(n),
            Atom::Lit(..) => Ok(()),
        }
    }

    fn stays_name(&self, n: &Name) -> Result<(), Error> {
        if self.failing.contains_key(n) {
            return unsupported(format!("the failing closure `{n}` used as a value"));
        }
        Ok(())
    }
}

fn unit() -> Atom {
    Atom::Lit(Literal::Unit, yan_diag::Span::default())
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEAD: &str = "module t\n\
        record Bad { code: i64 }\n\
        fn check(let x: i64) -> i64 fail Bad {\n ret x\n}\n\
        fn apply(let f: Fn(let i64) -> i64, let x: i64) -> i64 {\n let r: i64 = f(let x)\n ret r\n}\n\
        fn twice(let f: Fn(let i64) -> i64, let x: i64) -> i64 {\n let a: i64 = apply(let f, let x)\n\
         let b: i64 = apply(let f, let a)\n ret b\n}\n";

    fn opt(body: &str) -> Result<String, Error> {
        let (m, d) = yan_core::parse("t.yir", &format!("{HEAD}{body}"));
        assert!(d.is_empty(), "{d:?}");
        instantiate("t.yir", &m.expect("parses")).map(|m| yan_core::print(&m))
    }

    fn what(body: &str) -> String {
        match opt(body) {
            Err(Error::Unsupported(what)) => what,
            other => panic!("{other:?}"),
        }
    }

    const FAILING: &str = "fn [](let v: i64) -> i64 {\n let r: i64 = check(let v)?\n ret r\n }";

    #[test]
    fn failure_specialization_checks_work_before_cloning() {
        let source = format!(
            "{HEAD}fn go(let x: i64) -> i64 fail Bad {{\n let f: Fn(let i64) -> i64 = {FAILING}\n let r: i64 = twice(let f, let x)\n ret r\n}}\n"
        );
        let (m, d) = yan_core::parse("t.yir", &source);
        assert!(d.is_empty(), "{d:?}");
        let Err(Error::Diag(d)) =
            instantiate_with_budget("t.yir", &m.unwrap(), yan_core::budget::Work::new(0))
        else {
            panic!("expected a specialization budget diagnostic");
        };
        assert!(d.message.contains("instance, node or work budget"));
    }

    #[test]
    fn instantiates_each_function_the_closure_reaches() {
        let text = opt(&format!(
            "fn go(let x: i64) -> i64 fail Bad {{\n let f: Fn(let i64) -> i64 = {FAILING}\n\
             let r: i64 = twice(let f, let x)\n ret r\n}}\n"
        ))
        .expect("instantiates");
        let ty = "Fn(let i64) -> i64 fail Bad";
        assert!(
            text.contains(&format!(
                "let f: {ty} = fn [](let v: i64) -> i64 fail Bad {{"
            )),
            "{text}"
        );
        assert!(
            text.contains(&format!("let r: i64 = twice[{ty}](let f, let x)?")),
            "{text}"
        );
        let insts: Vec<&str> = text.lines().filter(|l| l.starts_with("inst fn")).collect();
        assert_eq!(
            insts,
            [
                format!("inst fn twice[{ty}](let f: {ty}, let x: i64) -> i64 fail Bad {{"),
                format!("inst fn apply[{ty}](let f: {ty}, let x: i64) -> i64 fail Bad {{"),
            ]
        );
        assert!(
            text.contains(&format!("let a: i64 = apply[{ty}](let f, let x)?")),
            "{text}"
        );
        assert!(text.contains("let r: i64 = f(let x)?"), "{text}");
        // The functions themselves stay for callers whose closures do not fail.
        assert!(text.contains("let r: i64 = f(let x)\n"), "{text}");
        let again = yan_core::parse("t.yir", &text).0.expect("parses");
        assert_eq!(yan_core::print(&again), text);
    }

    const GUARDED: &str = "record Worse { code: i64 }\n\
        fn guarded(let f: Fn(let i64) -> i64, let x: i64) -> i64 fail Worse {\n\
         let r: i64 = f(let x)\n ret r\n}\n";

    #[test]
    fn widens_the_fail_type_of_a_function_that_already_fails() {
        let text = opt(&format!(
            "{GUARDED}fn go(let x: i64) -> i64 fail Bad | Worse {{\n\
             let f: Fn(let i64) -> i64 = {FAILING}\n\
             let r: i64 = guarded(let f, let x)?\n ret r\n}}\n"
        ))
        .expect("instantiates");
        let ty = "Fn(let i64) -> i64 fail Bad | Worse";
        assert!(
            text.contains(&format!(
                "inst fn guarded[{ty}](let f: {ty}, let x: i64) -> i64 fail Bad | Worse {{"
            )),
            "{text}"
        );
        assert!(
            text.contains(&format!("let r: i64 = guarded[{ty}](let f, let x)?")),
            "{text}"
        );
        assert!(
            text.contains("fn guarded(let f: Fn(let i64) -> i64, let x: i64) -> i64 fail Worse {"),
            "{text}"
        );
    }

    #[test]
    fn refuses_a_fail_type_the_closure_does_not_admit() {
        assert_eq!(
            what(&format!(
                "{GUARDED}fn go(let x: i64) -> i64 fail Bad {{\n\
                 let f: Fn(let i64) -> i64 = {FAILING}\n\
                 let r: i64 = guarded(let f, let x)?\n ret r\n}}\n"
            )),
            "a closure failing with `Bad` passed to `guarded`, which fails with `Worse`"
        );
    }

    // Yan Core text has no union type argument yet (E017), so `r` is spelled with the function's
    // own `fail` type; the pass leaves a `let` type alone.
    #[test]
    fn a_try_call_takes_the_instance_and_its_union() {
        let text = opt(&format!(
            "{GUARDED}fn go(let x: i64) -> i64 fail Bad {{\n\
             let f: Fn(let i64) -> i64 = {FAILING}\n\
             let r: Result[i64, Worse] = try guarded(let f, let x)\n\
             let q: Result[i64, Bad] = try apply(let f, let x)\n ret x\n}}\n"
        ))
        .expect("instantiates");
        let ty = "Fn(let i64) -> i64 fail Bad";
        assert!(
            text.contains(&format!(
                "inst fn guarded[{ty}](let f: {ty}, let x: i64) -> i64 fail Worse | Bad {{"
            )),
            "{text}"
        );
        assert!(
            text.contains(&format!(
                "let r: Result[i64, Worse] = try guarded[{ty}](let f, let x)\n"
            )),
            "{text}"
        );
        assert!(
            text.contains(&format!(
                "inst fn apply[{ty}](let f: {ty}, let x: i64) -> i64 fail Bad {{"
            )),
            "{text}"
        );
        assert!(
            text.contains(&format!(
                "let q: Result[i64, Bad] = try apply[{ty}](let f, let x)\n"
            )),
            "{text}"
        );
    }

    const COUNT: &str = "fn count(let f: Fn(let i64) -> i64, let x: i64, let n: i64) -> i64 {\n\
         let a: i64 = f(let x)\n become count(let f, let a, let n)\n}\n";

    #[test]
    fn keeps_a_tail_call_that_passes_a_failing_parameter_on() {
        let text = opt(&format!(
            "{COUNT}fn go(let x: i64) -> i64 fail Bad {{\n\
             let f: Fn(let i64) -> i64 = {FAILING}\n\
             let r: i64 = count(let f, let x, let 3)\n ret r\n}}\n"
        ))
        .expect("instantiates");
        let ty = "Fn(let i64) -> i64 fail Bad";
        assert!(
            text.contains(&format!(
                "inst fn count[{ty}](let f: {ty}, let x: i64, let n: i64) -> i64 fail Bad {{"
            )),
            "{text}"
        );
        assert!(
            text.contains(&format!("become count[{ty}](let f, let a, let n)")),
            "{text}"
        );
        assert!(text.contains("become count(let f, let a, let n)"), "{text}");
    }

    const TAIL: &str =
        "fn tail(let f: Fn(let i64) -> i64, let x: i64) -> i64 {\n become f(let x)\n}\n";

    #[test]
    fn keeps_a_tail_call_of_the_failing_closure_itself() {
        let text = opt(&format!(
            "{TAIL}fn go(let x: i64) -> i64 fail Bad {{\n\
             let f: Fn(let i64) -> i64 = {FAILING}\n\
             let r: i64 = tail(let f, let x)?\n ret r\n}}\n"
        ))
        .expect("instantiates");
        let ty = "Fn(let i64) -> i64 fail Bad";
        assert!(
            text.contains(&format!(
                "inst fn tail[{ty}](let f: {ty}, let x: i64) -> i64 fail Bad {{\n    become f(let x)\n}}"
            )),
            "{text}"
        );
        assert_eq!(
            what(&format!(
                "{GUARDED}fn tail2(let f: Fn(let i64) -> i64, let x: i64) -> i64 fail Worse {{\n\
                 become f(let x)\n}}\n\
                 fn go(let x: i64) -> i64 fail Bad {{\n\
                 let f: Fn(let i64) -> i64 = {FAILING}\n\
                 let q: Result[i64, Worse] = try tail2(let f, let x)\n ret x\n}}\n"
            )),
            "a failing closure called by `become` from a function with another `fail` type"
        );
    }

    #[test]
    fn a_closure_with_its_own_fail_type_is_handled_in_a_function_without_one() {
        let own = "fn [](let v: i64) -> i64 fail Bad {\n let r: i64 = check(let v)?\n ret r\n }";
        let text = opt(&format!(
            "fn go(let x: i64) -> i64 {{\n let f: Fn(let i64) -> i64 = {own}\n\
             let q: Result[i64, Bad] = try apply(let f, let x)\n ret x\n}}\n"
        ))
        .expect("instantiates");
        let ty = "Fn(let i64) -> i64 fail Bad";
        assert!(text.contains(&format!("let f: {ty} = fn [](")), "{text}");
        assert!(
            text.contains(&format!(
                "let q: Result[i64, Bad] = try apply[{ty}](let f, let x)\n"
            )),
            "{text}"
        );
        assert_eq!(
            what(&format!(
                "fn go(let x: i64) -> i64 {{\n let f: Fn(let i64) -> i64 = {own}\n\
                 let r: i64 = apply(let f, let x)\n ret r\n}}\n"
            )),
            "the failure of `apply`, which calls a failing closure, is not handled in a function \
             without `fail`"
        );
    }

    #[test]
    fn leaves_a_module_without_failing_closures_alone() {
        let body = "fn go(let x: i64) -> i64 {\n let f: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {\n\
             ret v\n }\n let r: i64 = twice(let f, let x)\n ret r\n}\n";
        let (m, _) = yan_core::parse("t.yir", &format!("{HEAD}{body}"));
        let m = m.expect("parses");
        assert_eq!(instantiate("t.yir", &m).expect("runs"), m);
    }

    #[test]
    fn refuses_what_it_cannot_instantiate() {
        assert_eq!(
            what(&format!(
                "fn go(let x: i64) -> i64 {{\n let f: Fn(let i64) -> i64 = {FAILING}\n ret x\n}}\n"
            )),
            "a failing closure in a function without `fail`"
        );
        assert_eq!(
            what(&format!(
                "fn go(let x: i64) -> i64 fail Bad {{\n let f: Fn(let i64) -> i64 = {FAILING}\n\
                 let g: Fn(let i64) -> i64 = f\n ret x\n}}\n"
            )),
            "the failing closure `f` used as a value"
        );
        assert_eq!(
            what(&format!(
                "fn go(let x: i64) -> i64 fail Bad {{\n let f: Fn(let i64) -> i64 = {FAILING}\n\
                 let r: i64 = std.missing(let f, let x)\n ret r\n}}\n"
            )),
            "a failing closure passed to `std.missing`"
        );
    }

    #[test]
    fn a_try_on_a_call_of_the_closure_is_kept() {
        let text = opt(&format!(
            "fn go(let x: i64) -> i64 fail Bad {{\n let f: Fn(let i64) -> i64 = {FAILING}\n\
             let r: Result[i64, Bad] = try f(let x)\n ret x\n}}\n"
        ))
        .expect("instantiates");
        assert!(
            text.contains(
                "let f: Fn(let i64) -> i64 fail Bad = fn [](let v: i64) -> i64 fail Bad {"
            ),
            "{text}"
        );
        assert!(
            text.contains("let r: Result[i64, Bad] = try f(let x)\n"),
            "{text}"
        );
        assert_eq!(
            what(&format!(
                "fn go(let x: i64) -> i64 fail Bad {{\n let f: Fn(let i64) -> i64 = {FAILING}\n\
                 let r: Result[i64, Bad] = try f(let f)\n ret x\n}}\n"
            )),
            "the failing closure `f` used as a value"
        );
    }
}
