//! What a contract may change (8.4, RFC 0245). 8.5 decides by build mode whether a clause runs, so
//! no function a clause reaches changes something that outlives the clause.
//!
//! There are no mutable globals (R1323) and a clause passes no capability (R1600), so a function
//! reaches such a thing only through an argument. A body *may change* something when it, or a body
//! it calls, runs an operation that writes through a shared value (`registry::Entry::shares`), and
//! its own parameters can hold one: with no such parameter, what it writes is its own. The fact is
//! computed over the call graph, as the may-wait bit is (R1042).
//!
//! What a clause calls that its function was given is the caller's to say, so it is *asked* to have
//! no effect and each caller is checked where it gives it:
//!
//! - A function value, at the argument, as for a `par` parameter (R1292). What a function value may
//!   do follows it as its auto traits do (`carried::Auto`).
//! - A `dyn` value too, at the argument: it is a value and its trait's functions for it (R1004), so
//!   what it may do is what the impl for the type it was made from does.
//! - A type, at the call: a clause that calls a trait's function on a `T` runs the impl of the type
//!   given for `T` (`brought`).
//!
//! A caller that passes on its own parameter is asked in turn.

use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;

use yan_callgraph::Edge;
use yan_core::ast::*;
use yan_core::path::{Node, walk_body};
use yan_diag::{Diagnostic, Span};
use yan_std::registry;

use super::brought::{self, Ask, Asked, By, Made, Which};
use super::carried::Auto;
use super::closure_auto::Need;
use super::inst::{self, Analysis, GenericCall};
use super::{Cx, Globals, error, views};

/// What the text of a body says.
#[derive(Default)]
pub(super) struct Body {
    /// The first operation that writes something shared, as a message names it.
    writes: Option<String>,
    /// It runs [`EXPOSED`] or `asm`, so it needs no parameter to reach something shared.
    exposes: bool,
    /// What it calls of its parameters, and what a clause of its own does.
    calls: HashSet<Slot>,
    asks: HashSet<Slot>,
    gives: Vec<Give>,
    /// The trait functions it calls through a std function's bound, as a `dyn` value's or at the
    /// end of a value's life, and those a clause of its own calls.
    asks_of: Vec<(Ask, Span, By)>,
    clauses: Vec<Clause>,
    /// A clause of it calls something.
    has_clause: bool,
}

/// The operation that gives something shared out of nothing, a pointer from a number. A scope the
/// program runs in is another, and what changes it depends on other tasks, so it is a capability's
/// (E709, R1600).
const EXPOSED: &str = "std.ptr.with_exposed_provenance";

/// A function value given to the parameter `index` of each of `targets`.
struct Give {
    targets: Vec<String>,
    index: u16,
    at: Span,
    /// The callee and the parameter, as the source names them.
    callee: String,
    param: Name,
    /// By a clause, which may only give it to a callee that does not call it, or that has no
    /// effect through it.
    clause: bool,
    /// What says that a call of it may change something.
    effect: Option<(Auto, Name)>,
    /// The `dyn` values it may be or hold.
    boxed: Vec<Rc<Boxed>>,
    /// The parameters of the giving body it may be.
    given: HashSet<u16>,
}

/// What a `dyn` value was made from, or a type parameter whose values a closure holds: the type and
/// the traits whose functions a call may run on it.
#[derive(PartialEq)]
pub(super) struct Boxed {
    ty: Type,
    traits: Vec<String>,
}

impl Boxed {
    /// The calls that a call of `f` on the value may make.
    fn asks(&self, f: &Function) -> Vec<Ask> {
        match f {
            Some(f) => vec![Ask {
                which: Which::One(f.to_string()),
                receiver: self.ty.clone(),
                targs: Vec::new(),
            }],
            None => (self.traits.iter())
                .map(|tr| Ask::any(tr, &self.ty))
                .collect(),
        }
    }
}

/// A clause's call of a body of the module at its type arguments.
struct Clause {
    callee: String,
    targs: Vec<Option<TArg>>,
    at: Span,
}

/// How a function value is used, for what the binding that holds it gains later.
#[derive(Clone)]
pub(super) enum Use {
    /// Given as the argument of this index in the body's `gives`.
    Given(usize),
    Called(Function),
    /// Called by a clause.
    Asked(Function),
}

/// What a call of a value runs: the trait's function a dispatched call names, `Probe.look`, or
/// `None` for a function value, and for any function the value has.
type Function = Option<Rc<str>>;

/// A parameter of a body and what is called of it.
type Slot = (u16, Function);

/// The bodies of the module, by their call-graph keys.
#[derive(Default)]
pub(super) struct Changes {
    bodies: HashMap<String, Vec<(String, Body)>>,
    callees: HashMap<String, HashSet<String>>,
}

/// Where a write is: the function and the operation.
type Write = (String, String);

/// A parameter of the body of a key.
type At = (String, u16);

/// Whether a value of type `t` can lead to something its holder may change by `let`.
fn shares(g: &Globals<'_>, t: &Type) -> bool {
    yan_core::auto_traits::shares(&|n| g.decl(n), t)
        || views::holds_ptr(g, t)
        || views::holds_mut_view(g, t)
        || views::holds_arena_ref(g, t)
        || views::holds_handle(g, t)
}

/// What is called of each parameter: `seeds`, and by `edges` what is called of the parameter a body
/// gives its own to.
fn reached(
    seeds: impl IntoIterator<Item = (At, Function)>,
    edges: &[(At, At)],
) -> HashMap<At, HashSet<Function>> {
    let mut to: HashMap<&At, Vec<&At>> = HashMap::new();
    for (a, b) in edges {
        to.entry(a).or_default().push(b);
    }
    let mut found: HashMap<At, HashSet<Function>> = HashMap::new();
    let mut todo: Vec<(At, Function)> = seeds.into_iter().collect();
    while let Some((at, f)) = todo.pop() {
        if found.entry(at.clone()).or_default().insert(f.clone()) {
            let next = to.get(&at).into_iter().flatten();
            todo.extend(next.map(|t| ((*t).clone(), f.clone())));
        }
    }
    found
}

impl Changes {
    pub(super) fn add(
        &mut self,
        key: &str,
        item: &str,
        body: Body,
        callees: &HashSet<(String, Edge)>,
    ) {
        // Which body a dispatched call runs is known where its receiver's type is (`brought`).
        let to = self.callees.entry(key.to_owned()).or_default();
        to.extend((callees.iter().filter(|(_, e)| *e != Edge::Dyn)).map(|(k, _)| k.clone()));
        let bodies = self.bodies.entry(key.to_owned()).or_default();
        bodies.push((item.to_owned(), body));
    }

    fn all(&self) -> impl Iterator<Item = (&String, &String, &Body)> {
        (self.bodies.iter()).flat_map(|(k, bs)| bs.iter().map(move |(item, b)| (k, item, b)))
    }

    /// The bodies that may change something shared, each with where it is changed: the least fixed
    /// point over the calls. Memory behind a pointer made from a number is shared with every caller.
    fn writers<'a>(&'a self, g: &Globals<'_>, made: &'a [Made]) -> HashMap<&'a str, Write> {
        let exposes = |k: &str| self.bodies[k].iter().any(|(_, b)| b.exposes);
        let reaches = |k: &str| {
            g.body(k).is_some_and(|(_, f, _)| {
                (f.params.iter()).any(|p| matches!(p, Param::Value { ty, .. } if shares(g, ty)))
            })
        };
        let mut callers: HashMap<&str, Vec<&str>> = HashMap::new();
        for (k, to) in &self.callees {
            for t in to {
                callers.entry(t).or_default().push(k);
            }
        }
        for m in made.iter().filter(|m| m.by == By::Body) {
            callers.entry(&m.callee).or_default().push(&m.caller);
        }
        let mut todo: Vec<(&str, Write, bool)> = (self.all())
            .filter_map(|(k, _, b)| Some((k.as_str(), (k.clone(), b.writes.clone()?), false)))
            .collect();
        todo.sort_unstable();
        let mut todo = VecDeque::from(todo);
        let mut found: HashMap<&str, Write> = HashMap::new();
        while let Some((k, w, exposed)) = todo.pop_front() {
            let exposed = exposed || exposes(k);
            if found.contains_key(k) || !exposed && !reaches(k) {
                continue;
            }
            let mut up = callers.get(k).cloned().unwrap_or_default();
            up.sort_unstable();
            todo.extend(up.into_iter().map(|c| (c, w.clone(), exposed)));
            found.insert(k, w);
        }
        found
    }

    /// The edges by which a body has what a callee it gives its own parameter to has.
    fn edges(&self, clause: bool) -> Vec<(At, At)> {
        let mut out = Vec::new();
        for (k, _, b) in self.all() {
            for v in b.gives.iter().filter(|v| v.clause == clause) {
                for (t, i) in v
                    .targets
                    .iter()
                    .flat_map(|t| v.given.iter().map(move |i| (t, i)))
                {
                    out.push(((t.clone(), v.index), (k.clone(), *i)));
                }
            }
        }
        out
    }

    /// E017 where a std function or an operator compares, orders, hashes or shows a value whose type
    /// has a written impl of the trait: the backends run the derived one there (#4825), so the
    /// program would not do what it says. In a generic function it is at the call that gives the type.
    pub(super) fn written_impls(
        &self,
        g: &Globals<'_>,
        (file, src): (&str, &str),
        calls: &[GenericCall],
        out: &mut Vec<Diagnostic>,
    ) {
        const BUILT_IN: [&str; 5] = ["Eq", "Ord", "TotalOrd", "Hash", "Show"];
        let written = |i: &Impl| match i.trait_.path.as_slice() {
            [t] if !i.fns.is_empty() => BUILT_IN.iter().find(|b| *b == t).copied(),
            _ => None,
        };
        let impls = g.ast.items.iter().filter_map(|it| match &it.kind {
            ItemKind::Impl(i) => written(i),
            _ => None,
        });
        if impls.count() == 0 {
            return;
        }
        let asks = self.all().flat_map(|(k, item, b)| {
            let std = |a: &Ask| matches!(&a.which, Which::Any(t) if BUILT_IN.contains(&t.as_str()));
            (b.asks_of.iter().filter(move |(a, ..)| std(a))).map(|(a, at, _)| Asked {
                caller: k.clone(),
                item: item.clone(),
                ask: a.clone(),
                at: *at,
                by: By::Contract(None),
            })
        });
        let asks: Vec<Asked> = asks.collect();
        let made = calls.iter().map(Made::body).collect();
        let mut analysis = Analysis::new();
        let made = brought::resolved(g, made, asks, &mut analysis);
        let mut found: Vec<(Span, &str, String)> = (made.iter())
            .filter(|m| m.by != By::Body)
            .filter_map(|m| {
                let i = g.methods.impl_of(&m.callee)?;
                let (tr, ty) = (written(i)?, yan_core::type_text(&i.for_ty));
                let what = yan_diag::message("E017.written_impl", &[("tr", tr), ("ty", &ty)]);
                let msg = yan_diag::message("E017.unsupported", &[("what", &what)]);
                Some((m.at, m.item.as_str(), msg))
            })
            .collect();
        found.sort_unstable_by(|a, b| (a.0.line, a.0.col, &a.2).cmp(&(b.0.line, b.0.col, &b.2)));
        found.dedup_by_key(|(at, item, _)| (*at, *item));
        for (at, item, msg) in found {
            out.push(error(file, src, item, "E017", at, msg));
        }
        out.extend(analysis.diagnostic(file, src));
    }

    /// E621 at each clause that may change something, and at each argument and each call that gives
    /// a clause of the callee something that may.
    pub(super) fn check(
        &self,
        g: &Globals<'_>,
        (file, src): (&str, &str),
        calls: &[GenericCall],
        dispatches: &inst::Dispatches,
        out: &mut Vec<Diagnostic>,
    ) {
        if !self.all().any(|(_, _, b)| b.has_clause) {
            return;
        }
        let slots = |of: fn(&Body) -> &HashSet<Slot>| {
            (self.all()).flat_map(move |(k, _, b)| {
                (of(b).iter()).map(move |(i, f)| ((k.clone(), *i), f.clone()))
            })
        };
        let called = reached(slots(|b| &b.calls), &self.edges(false));
        // A clause that gives a parameter of its function to a callee that calls it asks it.
        let by_clause = (self.edges(true).into_iter()).flat_map(|(to, p)| {
            (called.get(&to).into_iter().flatten()).map(move |f| (p.clone(), f.clone()))
        });
        let asked = reached(slots(|b| &b.asks).chain(by_clause), &self.edges(false));
        let mut found: Vec<(Span, &str, String)> = Vec::new();
        let mut asks = Vec::new();
        for (k, item, b) in self.all() {
            let ask = |ask, at, by| Asked {
                caller: k.clone(),
                item: item.clone(),
                ask,
                at,
                by,
            };
            asks.extend((b.asks_of.iter()).map(|(a, at, by)| ask(a.clone(), *at, by.clone())));
            for v in &b.gives {
                let by = if v.clause { &called } else { &asked };
                let functions: HashSet<&Function> = (v.targets.iter())
                    .filter_map(|t| by.get(&(t.clone(), v.index)))
                    .flatten()
                    .collect();
                if functions.is_empty() {
                    continue;
                }
                if let Some((why, n)) = &v.effect {
                    let (f, p) = (&v.callee, &v.param);
                    let msg = match why {
                        Auto::Made => {
                            yan_diag::message("E621.given_made", &[("f", f), ("p", p), ("n", n)])
                        }
                        Auto::Shared => {
                            yan_diag::message("E621.given_shared", &[("f", f), ("p", p), ("n", n)])
                        }
                        _ => yan_diag::message("E621.given", &[("f", f), ("p", p), ("n", n)]),
                    };
                    found.push((v.at, item, msg));
                }
                let by = By::Contract((!v.clause).then(|| v.callee.clone()));
                asks.extend(
                    (v.boxed.iter())
                        .flat_map(|b| functions.iter().flat_map(|f| b.asks(f)))
                        .map(|a| ask(a, v.at, by.clone())),
                );
            }
        }
        for (k, ds) in dispatches {
            for (item, d) in self
                .bodies
                .get(k)
                .into_iter()
                .flatten()
                .flat_map(|(item, _)| ds.values().map(move |d| (item, d)))
            {
                asks.push(Asked {
                    caller: k.clone(),
                    item: item.clone(),
                    ask: Ask::of(d),
                    at: Span::default(),
                    by: By::Body,
                });
            }
        }
        let mut made: Vec<Made> = calls.iter().map(Made::body).collect();
        for (k, item, b) in self.all() {
            made.extend(b.clauses.iter().map(|c| Made {
                caller: k.clone(),
                item: item.clone(),
                callee: c.callee.clone(),
                targs: c.targs.clone(),
                at: c.at,
                by: By::Contract(None),
            }));
        }
        let mut analysis = Analysis::new();
        let made = brought::resolved(g, made, asks, &mut analysis);
        let writers = self.writers(g, &made);
        // A clause of Yan Agent or Yan is a helper of its own, which the source has not.
        let reaches = |(f, op): &Write| match f.starts_with("__") {
            true => yan_diag::message("E621.writes", &[("op", op)]),
            false => yan_diag::message("E621.reaches_write", &[("f", f), ("op", op)]),
        };
        for m in &made {
            let (By::Contract(whose), Some(w)) = (&m.by, writers.get(m.callee.as_str())) else {
                continue;
            };
            let msg = match whose {
                None => reaches(w),
                Some(f) => yan_diag::message("E621.brings", &[("f", f), ("m", &w.0), ("op", &w.1)]),
            };
            found.push((m.at, &m.item, msg));
        }
        found.sort_unstable_by(|a, b| (a.0.line, a.0.col, &a.2).cmp(&(b.0.line, b.0.col, &b.2)));
        found.dedup_by_key(|(at, item, _)| (*at, *item));
        for (at, item, msg) in found {
            out.push(error(file, src, item, "E621", at, msg));
        }
        out.extend(analysis.diagnostic(file, src));
    }
}

/// Whether `b` writes the variable `n`, a closure in it that writes one it captures included.
fn writes(b: &Block, n: &Name) -> bool {
    let mut found = false;
    walk_body(b, &mut |_, node| {
        found |= match node {
            Node::Stmt(s) => match &s.kind {
                StmtKind::Assign { place, rhs, .. } => {
                    place.root == *n || matches!(rhs, Rhs::Move(p) if p.root == *n)
                }
                StmtKind::Let { rhs, .. } | StmtKind::Rhs(rhs) => {
                    matches!(rhs, Rhs::Move(p) if p.root == *n)
                }
                _ => false,
            },
            Node::Arg(Arg::Value(Conv::Inout | Conv::Sink, Atom::Name(m, _), _)) => m == n,
            Node::Arg(Arg::Place(p, _)) => p.root == *n,
            _ => false,
        };
    });
    found
}

/// The binding an argument names, whole or through a part.
fn arg_name(a: &Arg) -> Option<(&Name, Span)> {
    match a {
        Arg::Value(_, Atom::Name(n, sp), _) => Some((n, *sp)),
        Arg::Place(p, _) => Some((&p.root, p.root_span)),
        _ => None,
    }
}

impl Cx<'_, '_> {
    /// Each parameter that can hold a function value may be what the caller gives.
    pub(super) fn given_params(&mut self) {
        for (i, p) in self.def.params.iter().enumerate() {
            if let Param::Value { name, ty, .. } = p
                && self.can_hold_closure(ty)
                && let Some(b) = self.env.get_mut(name)
            {
                b.auto_captures.push((Auto::Given(i as u16), name.clone()));
            }
        }
    }

    /// What makes a call of the closure literal `c` change something: a capability it uses, a
    /// variable it captures by reference and writes, a shared value it captures or is given,
    /// [`EXPOSED`] or `asm`, and a function value it is given. A value of a type parameter it holds
    /// may bring the parameter's impls.
    pub(super) fn closure_effects(&self, c: &Closure, caps: &[(Name, Type)]) -> Vec<(Auto, Name)> {
        let alloc = |t: &Type| matches!(t, Type::Named(n) if n.path == ["Alloc"]);
        let mut out: Vec<(Auto, Name)> = (caps.iter())
            .filter(|(_, t)| !alloc(t))
            .map(|(n, _)| (Auto::Effect, n.clone()))
            .collect();
        let mut held = Vec::new();
        for (conv, n, _) in &c.captures {
            if *conv == Conv::Inout && writes(&c.body, n) {
                out.push((Auto::Effect, n.clone()));
            }
            held.extend(self.env.get(n).and_then(|b| b.ty.as_ref()).map(|t| (n, t)));
        }
        for p in &c.params {
            if let Param::Value { name, ty, .. } = p {
                held.push((name, ty));
                if views::holds_fn(self.g, ty) || views::holds_dyn(self.g, ty) {
                    out.push((Auto::Effect, name.clone()));
                }
            }
        }
        for (n, t) in held {
            if shares(self.g, t) {
                out.push((Auto::Shared, n.clone()));
            }
            for p in inst::tparams(self.def, self.outer) {
                if !p.bounds.is_empty() && yan_core::subst::names(t, &p.name) {
                    let traits = p.bounds.iter().map(|b| b.path.join(".")).collect();
                    let ty = inst::param(&p.name);
                    out.push((Auto::Boxed(Rc::new(Boxed { ty, traits })), n.clone()));
                }
            }
        }
        walk_body(&c.body, &mut |_, n| match n {
            Node::Call(k) if k.path.join(".") == EXPOSED => {
                out.push((Auto::Effect, k.path.join(".")));
            }
            Node::Stmt(s) if matches!(s.kind, StmtKind::Asm { .. }) => {
                out.push((Auto::Effect, "asm".into()));
            }
            _ => {}
        });
        out
    }

    /// A function value, or a `dyn` value, that a function of the module makes may do what its
    /// caller cannot see.
    pub(super) fn made_elsewhere(&self, c: &Call, ty: Option<&Type>) -> Option<(Auto, Name)> {
        let name = c.path.join(".");
        let std = registry::id(&name).is_some() && self.g.function(&name).is_none();
        let held = ty.is_some_and(|t| views::holds_fn(self.g, t) || views::holds_dyn(self.g, t));
        (!std && held).then_some((Auto::Made, name))
    }

    /// What the `dyn` value of type `to` made from `place` may do: what the impls for the type of
    /// `place` do, and what the function values it holds do.
    pub(super) fn boxed(&self, place: &Place, to: Option<&Type>) -> Vec<(Auto, Name)> {
        let held = self.env.get(&place.root).map(|b| b.auto_captures.clone());
        let mut out: Vec<(Auto, Name)> = (held.into_iter().flatten())
            .filter(|(a, _)| !matches!(a, Auto::Send | Auto::Sync | Auto::Freeze | Auto::Open))
            .collect();
        out.push(match (to, self.value_ty(place)) {
            (Some(Type::Dyn(tr)), Some(ty)) => {
                let traits = self.g.with_supers(&tr.path.join("."));
                let boxed = Rc::new(Boxed { ty, traits });
                (Auto::Boxed(boxed), place.root.clone())
            }
            _ => (Auto::Effect, place.root.clone()),
        });
        out
    }

    /// The write the std function `name` does, as a message names it.
    fn std_write(&self, name: &str) -> Option<String> {
        let e = registry::entry(registry::id(name)?);
        let op = name.rsplit('.').next().unwrap_or(name);
        e.shares.then(|| format!("`{op}`"))
    }

    /// The trait functions that the std function `name` may call at the call's type arguments.
    fn std_asks(&self, c: &Call, name: &str) -> Vec<Ask> {
        let bounds = registry::id(name).and_then(|id| registry::type_bounds(registry::entry(id)));
        (c.targs.iter().zip(bounds.into_iter().flatten()))
            .filter_map(|(a, bs)| match a {
                TArg::Type(t) => Some((t, bs)),
                TArg::Nat(_) => None,
            })
            .flat_map(|(t, bs)| {
                (bs.into_iter().flat_map(brought::through)).map(move |tr| Ask::any(tr, t))
            })
            .collect()
    }

    /// Checks each value whose functions the call `c` calls, or gives a function that may: the
    /// function value it calls, the receiver of a call that a `dyn` value or a type parameter
    /// dispatches, with the function values that call gives it, and the arguments of a std
    /// function that calls its callback or its parameters' trait.
    fn values_called(&mut self, c: &Call, name: &str, how: fn(Function) -> Use) {
        if c.path.len() == 1 && self.env.contains_key(name) {
            let how = how(None);
            self.auto_check(&name.to_owned(), c.span, Need::Contract { how });
            return;
        }
        let std = registry::id(name).map(registry::entry);
        let calls = match std {
            Some(e) => {
                e.callback
                    || registry::type_bounds(e).is_some_and(|b| b.iter().any(|b| !b.is_empty()))
            }
            None => self.dispatched(c),
        };
        if !calls {
            return;
        }
        for (i, (n, at)) in c.args.iter().filter_map(arg_name).enumerate() {
            if self.has_values(n) {
                let how = how((std.is_none() && i == 0).then(|| name.into()));
                self.auto_check(n, at, Need::Contract { how });
            }
        }
    }

    /// Whether the type of the receiver of `c`, a trait's function, does not say which body runs.
    fn dispatched(&self, c: &Call) -> bool {
        let to = self.method_targets(c);
        !to.is_empty() && to.iter().all(|(_, e)| *e == Edge::Dyn)
    }

    /// Records what the call `c` of a body does itself.
    pub(super) fn note_change(&mut self, c: &Call, name: &str, own: bool) {
        if !own && !self.env.contains_key(name) {
            self.changes.writes = self.changes.writes.take().or(self.std_write(name));
            self.changes.exposes |= name == EXPOSED;
            let asks = self.std_asks(c, name).into_iter();
            (self.changes.asks_of).extend(asks.map(|a| (a, c.span, By::Body)));
        }
        if !own {
            self.values_called(c, name, Use::Called);
        }
    }

    /// A write of a place under `root` that goes through a view it holds.
    pub(super) fn note_view_write(&mut self, root: &Name) {
        let ty = self.env.get(root).and_then(|b| b.ty.as_ref());
        if ty.is_some_and(|t| views::holds_mut_view(self.g, t)) {
            (self.changes.writes).get_or_insert_with(|| format!("a write through `{root}`"));
        }
    }

    pub(super) fn note_asm(&mut self) {
        self.changes.writes.get_or_insert_with(|| "`asm`".into());
        self.changes.exposes = true;
    }

    /// Records the function values the call `c` gives `f`, called `callee`, whose bodies are
    /// `targets`.
    fn gives(&mut self, c: &Call, targets: &[String], callee: &str, f: &FnDef, clause: bool) {
        // Which body a dispatched call gives them to is not known here, so it may call them
        // (`values_called`).
        if c.args.len() != f.params.len() || self.dispatched(c) {
            return;
        }
        for (i, (a, p)) in c.args.iter().zip(&f.params).enumerate() {
            let (Some((n, at)), Param::Value { name, .. }) = (arg_name(a), p) else {
                continue;
            };
            if !self.has_values(n) {
                continue;
            }
            self.changes.gives.push(Give {
                targets: targets.to_vec(),
                index: i as u16,
                at,
                callee: callee.to_owned(),
                param: name.clone(),
                clause,
                effect: None,
                boxed: Vec::new(),
                given: HashSet::new(),
            });
            let how = Use::Given(self.changes.gives.len() - 1);
            self.auto_check(n, at, Need::Contract { how });
        }
    }

    /// The bodies of the module that `c` calls, and the signature its arguments meet.
    fn bodies_called(&self, c: &Call) -> (Vec<String>, Option<FnDef>) {
        let name = c.path.join(".");
        if let Some((k, f)) = self.g.function(&name) {
            return (vec![k.to_owned()], Some(f.clone()));
        }
        let keys: Vec<String> = (self.method_targets(c).into_iter())
            .filter(|(_, e)| *e != Edge::Dyn)
            .map(|(k, _)| k)
            .collect();
        let f = (keys.first()).and_then(|k| self.g.body(k).map(|(_, f, _)| f.clone()));
        (keys, f)
    }

    /// Records the function values the call `c` of `f` in a body gives it.
    pub(super) fn gives_args(&mut self, c: &Call, callee: &str, f: &FnDef) {
        if (c.args.iter()).any(|a| arg_name(a).is_some_and(|(n, _)| self.has_values(n))) {
            let (targets, _) = self.bodies_called(c);
            self.gives(c, &targets, callee, f, false);
        }
    }

    fn has_values(&self, n: &Name) -> bool {
        (self.env.get(n).and_then(|b| b.ty.as_ref())).is_some_and(|t| self.can_hold_closure(t))
    }

    /// What the facts say of a function value used as `how`.
    pub(super) fn value_told(&mut self, how: Use, at: Span, facts: &[(Auto, Name)]) {
        let given = facts.iter().filter_map(|(a, _)| match a {
            Auto::Given(i) => Some(*i),
            _ => None,
        });
        let boxed = facts.iter().filter_map(|(a, _)| match a {
            Auto::Boxed(b) => Some(b.clone()),
            _ => None,
        });
        let effect = (facts.iter())
            .find(|(a, _)| matches!(a, Auto::Effect | Auto::Shared | Auto::Made))
            .cloned();
        match how {
            Use::Given(k) => {
                let v = &mut self.changes.gives[k];
                v.given.extend(given);
                v.boxed.extend(boxed);
                v.effect = v.effect.take().or(effect);
            }
            Use::Called(f) => {
                (self.changes.calls).extend(given.map(|i| (i, f.clone())));
                let asks = boxed.flat_map(|b| b.asks(&f));
                (self.changes.asks_of).extend(asks.map(|a| (a, at, By::Body)));
                // What a function value does, the body that makes it does; a `dyn` value's
                // functions run only here.
                if let (Some(_), Some((Auto::Made, n))) = (&f, effect) {
                    let op = || format!("a call of what `{n}` makes");
                    self.changes.writes.get_or_insert_with(op);
                }
            }
            Use::Asked(f) => {
                (self.changes.asks).extend(given.map(|i| (i, f.clone())));
                let by = By::Contract(None);
                let asks = boxed.flat_map(|b| b.asks(&f));
                (self.changes.asks_of).extend(asks.map(|a| (a, at, by.clone())));
                if let Some((_, n)) = effect
                    && self.reported.insert(format!("contract:{at:?}"))
                {
                    let msg = yan_diag::message("E621.calls_value", &[("n", &n)]);
                    self.err("E621", at, msg);
                }
            }
        }
    }

    /// Checks a clause's call: E621 where it writes something shared itself or calls a function
    /// value that may change something; a call of bodies of the module waits for their facts.
    pub(crate) fn clause_changes(&mut self, e: &Expr) {
        let Expr::Call(c) = e else { return };
        self.changes.has_clause = true;
        let name = c.path.join(".");
        let local = c.path.len() == 1 && self.env.contains_key(&name);
        if local || self.g.function(&name).is_none() && registry::id(&name).is_some() {
            self.values_called(c, &name, Use::Asked);
            if let Some(op) = self.std_write(&name).filter(|_| !local) {
                let msg = yan_diag::message("E621.writes", &[("op", &op)]);
                self.err("E621", c.span, msg);
            } else if !local {
                let (at, by) = (c.span, By::Contract(None));
                let asks = self.std_asks(c, &name).into_iter();
                (self.changes.asks_of).extend(asks.map(|a| (a, at, by.clone())));
            }
            return;
        }
        if self.dispatched(c) {
            self.values_called(c, &name, Use::Asked);
            if let Some(receiver) = self.receiver(c).cloned() {
                let ask = Ask {
                    which: Which::One(name.clone()),
                    receiver,
                    targs: c.targs.clone(),
                };
                (self.changes.asks_of).push((ask, c.span, By::Contract(None)));
            }
        }
        let (targets, f) = self.bodies_called(c);
        if let Some(f) = f {
            self.gives(c, &targets, &name, &f, true);
        }
        for callee in targets {
            let targs = match self.g.function(&name) {
                Some(_) => c.targs.iter().cloned().map(Some).collect(),
                None => brought::targs_of(self.g, &callee, &c.targs, &self.arg_types(c)),
            };
            let at = c.span;
            self.changes.clauses.push(Clause { callee, targs, at });
        }
    }

    /// The end of a value of type `t`, made here, runs its `Drop` and those of its parts (5.4).
    pub(super) fn note_drop(&mut self, t: &Type, at: Span) {
        if !self.g.methods.of_trait_named("Drop").is_empty() && !self.is_copy(Some(t)) {
            (self.changes.asks_of).push((Ask::any("Drop", t), at, By::Body));
        }
    }
}
