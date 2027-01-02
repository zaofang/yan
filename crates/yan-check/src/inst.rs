//! Facts about the type parameters of generic bodies, decided at the calls that instantiate them
//! (6.4, R1040, R1246; #2758, #2775). A generic body, a function or a method, may send a value of
//! a type built from its type parameters to another task, or call a std trait's function through
//! a bound on one. Whether that is an error depends on the type arguments, so the fact is kept as
//! the type it holds of, over the body's parameters (`Box[T]`, not only `T`), and decided at each
//! call after substituting the call's type arguments: Send by R1040's one computation,
//! `auto_traits`. Where the instantiated type still names the caller's own type parameters, the
//! fact passes on to the caller, and is decided at the caller's callers.
//!
//! A call through a bound, or on a `dyn` value, names no body. Generic code is monomorphized per
//! instantiation (10.1, R1231), so a call through a bound is a call of the one body the type of
//! its receiver selects, once the bound's parameter is instantiated; a call on a `dyn` value is a
//! call through the vtable that the coercion to `dyn` builds for the value's type (R1004), so it
//! is a call of each of the trait's bodies for that type, made where the value is coerced.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use yan_core::ast::{Arg, Atom, Call, FnDef, Name, Named, TArg, TParam, Type};
use yan_core::auto_traits::{auto_traits, holds_mutex};
use yan_core::budget::Work;
use yan_core::{subst, type_text};
use yan_diag::{Diagnostic, Span};

use super::{BoundCall, Cx, Globals, Kind, error};

/// A call of a generic body of the module, a function or a method resolved to one body (#2758),
/// or a call through a bound that the instantiation of a caller resolves (#2775 item 1).
pub(crate) struct GenericCall {
    /// The calling body's key in the call graph.
    pub caller: String,
    pub item: String,
    /// The called body's key: a function's path, or `Type.m` for a method (decision #2747).
    pub callee: String,
    /// One for each of the callee's type parameters in the order of `tparams`; `None` for an
    /// impl parameter that no argument's type fixes (`Methods::call_targs`, #2775 item 4).
    pub targs: Vec<Option<TArg>>,
    pub span: Span,
}

/// A call through a bound in a generic body, on a receiver whose type names a type parameter of
/// the body: the name it calls, and its receiver's type and its type arguments over the body's
/// parameters (R1343).
#[derive(Clone)]
pub(crate) struct Dispatch {
    pub(crate) name: String,
    receiver: Type,
    pub(crate) targs: Vec<TArg>,
}

/// Facts about the type parameters of each generic body by its key: the type a fact holds of,
/// over the body's parameters, by its text and what the fact is.
pub(crate) type Facts<W> = HashMap<String, BTreeMap<(String, W), Type>>;

/// The calls through a bound of each generic body by its key, by their text.
pub(crate) type Dispatches = HashMap<String, BTreeMap<String, Dispatch>>;

/// Nested instances allowed before polymorphic recursion is E275 (R772): a fact whose type nests
/// deeper, or grows past `SIZE` nodes, comes from a body that instantiates itself at a growing
/// type, which no number of instances ends.
const DEPTH: usize = yan_core::budget::INSTANCE_DEPTH;
const SIZE: usize = 4096;

/// The type parameters of a body: its own, then those of the impl it belongs to (`outer`, RFC
/// 0114), in the order of a `GenericCall`'s type arguments (#2758).
pub(crate) fn tparams<'a>(
    def: &'a FnDef,
    outer: &'a [TParam],
) -> impl Iterator<Item = &'a TParam> + Clone {
    def.tparams.iter().chain(outer)
}

/// The type parameter of a body, `def` of an impl with type parameters `outer`, that `t` names,
/// if it is one.
pub(crate) fn own_tparam(def: &FnDef, outer: &[TParam], t: &TArg) -> Option<Name> {
    let TArg::Type(Type::Named(n)) = t else {
        return None;
    };
    let [name] = &n.path[..] else {
        return None;
    };
    (n.args.is_empty() && tparams(def, outer).any(|p| p.name == *name)).then(|| name.clone())
}

/// Type parameter `p` as a type.
pub(crate) fn param(p: &str) -> Type {
    Type::Named(Named {
        path: vec![p.to_owned()],
        args: Vec::new(),
    })
}

fn names_any<'a>(t: &Type, mut ps: impl Iterator<Item = &'a TParam>) -> bool {
    ps.any(|p| subst::names(t, &p.name))
}

/// What a substitution puts in for a name, by the name's text.
pub(crate) trait Bindings {
    fn bound(&self, name: &str) -> Option<&TArg>;
}

impl Bindings for HashMap<&str, &TArg> {
    fn bound(&self, name: &str) -> Option<&TArg> {
        self.get(name).copied()
    }
}

impl Bindings for subst::Env {
    fn bound(&self, name: &str) -> Option<&TArg> {
        self.get(name)
    }
}

/// Whether `t` with the types of `env` put in fits the instantiation bound (R772): at most
/// `DEPTH` levels and `SIZE` nodes. Measured without constructing it.
pub(crate) fn fits_bound(t: &Type, env: &impl Bindings) -> bool {
    fits(t, Some(env), 0, &mut Work::new(SIZE))
}

/// Count a substituted type without constructing it. Replacement arguments are already
/// in the caller's scope, so the callee's substitution does not recurse into them.
fn fits<E: Bindings>(t: &Type, env: Option<&E>, depth: usize, nodes: &mut Work) -> bool {
    if let (Some(env), Type::Named(n)) = (env, t)
        && n.args.is_empty()
        && let Some(TArg::Type(t)) = match n.path.as_slice() {
            [name] => env.bound(name),
            // An associated type, such as `Self.A` (R1216).
            path => env.bound(&path.join(".")),
        }
    {
        return fits::<E>(t, None, depth, nodes);
    }
    if depth > DEPTH || !nodes.charge(1) {
        return false;
    }
    let mut child = |t: &Type| fits(t, env, depth + 1, nodes);
    match t {
        Type::Named(n) | Type::Dyn(n) => n.args.iter().all(|a| match a {
            TArg::Type(t) => child(t),
            TArg::Nat(_) => true,
        }),
        Type::Tuple(ts) | Type::Union(ts) => ts.iter().all(child),
        Type::Fn(f) => {
            f.params.iter().all(|(_, t)| child(t))
                && child(&f.ret)
                && f.fail.as_deref().is_none_or(child)
        }
        Type::Refined { ty, .. } => child(ty),
    }
}

/// The shared work allowance for all generic fact passes.
pub(crate) struct Analysis {
    work: Work,
    stopped: Option<(Span, String)>,
}

impl Analysis {
    pub(crate) fn new() -> Self {
        Self {
            work: Work::new(1_000_000),
            stopped: None,
        }
    }

    fn charge(&mut self, c: &GenericCall, units: usize) -> bool {
        self.charge_at(c.span, &c.item, units)
    }

    /// Counts `units` of work at `span` of `item`; false once the allowance is spent.
    pub(crate) fn charge_at(&mut self, span: Span, item: &str, units: usize) -> bool {
        if self.stopped.is_some() {
            return false;
        }
        if !self.work.charge(units) {
            self.stopped = Some((span, item.to_owned()));
            return false;
        }
        true
    }

    pub(crate) fn diagnostic(self, file: &str, src: &str) -> Option<Diagnostic> {
        let (span, item) = self.stopped?;
        let msg = yan_diag::message(
            "E017.unsupported",
            &[("what", "generic analysis exceeding its total work budget")],
        );
        Some(error(file, src, &item, "E017", span, msg))
    }
}

/// A fact's type at one call of its body.
pub(crate) enum At {
    Type(Type),
    /// It names an impl parameter the call does not fix.
    Unfixed(Name),
    /// It nests past the instantiation bound (R772).
    Deep,
}

/// Fact type `t` of `c`'s callee at `c`, or None when the callee is not a body of the module.
fn at(g: &Globals, c: &GenericCall, t: &Type) -> Option<At> {
    at_args(g, &c.callee, &c.targs, t)
}

/// Type `t` over the type parameters of body `callee`, at a call that gives it `targs`.
pub(crate) fn at_args(g: &Globals, callee: &str, targs: &[Option<TArg>], t: &Type) -> Option<At> {
    let (_, f, outer) = g.body(callee)?;
    let mut env = HashMap::new();
    for (p, a) in tparams(f, outer).zip(targs) {
        match a {
            Some(a) => {
                env.insert(p.name.as_str(), a);
            }
            None if subst::names(t, &p.name) => return Some(At::Unfixed(p.name.clone())),
            None => {}
        }
    }
    if !fits_bound(t, &env) {
        return Some(At::Deep);
    }
    let env = env
        .into_iter()
        .filter(|(p, _)| subst::names(t, p))
        .map(|(p, a)| (p.to_owned(), a.clone()))
        .collect();
    let mut t = t.clone();
    subst::ty(&mut t, &env, &mut |_| {});
    Some(At::Type(t))
}

/// The calls through a bound of each body, `dispatches`, resolved at the calls that instantiate
/// it: a call whose receiver's type, after substituting the instantiating call's type
/// arguments, selects one body is a call of that body from the instantiating call's caller, at
/// its span; one whose receiver's type still names a type parameter of that caller is a call
/// through a bound there. Gives `calls` with the calls so resolved, until none is added, the
/// calls through a bound of each body then, and the instantiating calls whose receiver's type
/// nests past the bound (R772). `bodies` takes the caller and the body of each call so resolved,
/// those of a body without type parameters too, which `calls` has no use for.
pub(crate) fn resolved(
    g: &Globals,
    mut dispatches: Dispatches,
    mut calls: Vec<GenericCall>,
    bodies: &mut BTreeSet<(String, String)>,
    analysis: &mut Analysis,
) -> (Vec<GenericCall>, Dispatches, Deep) {
    let id = |c: &GenericCall| {
        let targs: Vec<String> = (c.targs.iter())
            .map(|a| match a {
                Some(TArg::Type(t)) => type_text(t),
                Some(TArg::Nat(n)) => n.clone(),
                None => "_".to_owned(),
            })
            .collect();
        (c.caller.clone(), c.callee.clone(), targs, c.span)
    };
    let mut seen: HashSet<_> = calls.iter().map(id).collect();
    let mut deep = BTreeSet::new();
    loop {
        let mut grew = false;
        let mut i = 0;
        while i < calls.len() {
            let c = &calls[i];
            i += 1;
            let Some((_, caller, outer)) = g.body(&c.caller) else {
                continue;
            };
            if !analysis.charge(c, 1) {
                return (calls, dispatches, deep);
            }
            let Some(ds) = dispatches.get(&c.callee) else {
                continue;
            };
            let work = ds
                .values()
                .fold(1_usize, |n, d| n.saturating_add(1 + d.targs.len()));
            if !analysis.charge(c, work) {
                return (calls, dispatches, deep);
            }
            let found: Vec<Dispatch> = (dispatches.get(&c.callee).into_iter().flatten())
                .map(|(_, d)| d.clone())
                .collect();
            let mut added = Vec::new();
            for d in found {
                let receiver = match at(g, c, &d.receiver) {
                    Some(At::Type(t)) => t,
                    Some(At::Deep) => {
                        deep.insert((c.callee.clone(), c.span, c.item.clone()));
                        continue;
                    }
                    _ => continue,
                };
                let targs: Option<Vec<TArg>> = (d.targs.iter())
                    .map(|a| match a {
                        TArg::Type(t) => match at(g, c, t)? {
                            At::Type(t) => Some(TArg::Type(t)),
                            At::Deep => {
                                deep.insert((c.callee.clone(), c.span, c.item.clone()));
                                None
                            }
                            At::Unfixed(_) => None,
                        },
                        n => Some(n.clone()),
                    })
                    .collect();
                let Some(targs) = targs else { continue };
                if let Some(key) = g.methods.resolve(&g.module, &d.name, &receiver) {
                    bodies.insert((c.caller.clone(), key.clone()));
                    if let Some(ta) = g.methods.call_targs(&key, &targs, &[Some(&receiver)]) {
                        added.push(GenericCall {
                            caller: c.caller.clone(),
                            item: c.item.clone(),
                            callee: key,
                            targs: ta,
                            span: c.span,
                        });
                    }
                } else if names_any(&receiver, tparams(caller, outer)) {
                    let d = Dispatch {
                        name: d.name,
                        receiver,
                        targs,
                    };
                    let text = d.text();
                    let mine = dispatches.entry(c.caller.clone()).or_default();
                    grew |= mine.insert(text, d).is_none();
                }
            }
            for n in added {
                if seen.insert(id(&n)) {
                    calls.push(n);
                    grew = true;
                }
            }
        }
        if !grew {
            return (calls, dispatches, deep);
        }
    }
}

/// Facts about the type parameters of each generic body, carried to each caller whose own type
/// parameters the fact's type names once a call's type arguments are substituted, directly or
/// through another generic body, until none grows. A fact `decided` at a call is reported there
/// and not carried on.
pub(crate) fn forwarded<W: Clone + Ord>(
    g: &Globals,
    mut facts: Facts<W>,
    calls: &[GenericCall],
    decided: impl Fn(&Type, &W) -> bool,
    analysis: &mut Analysis,
) -> Facts<W> {
    loop {
        let mut grew = false;
        for c in calls {
            let Some((_, caller, outer)) = g.body(&c.caller) else {
                continue;
            };
            if !analysis.charge(c, 1 + facts.get(&c.callee).map_or(0, BTreeMap::len)) {
                return facts;
            }
            let found: Vec<(Type, W)> = (facts.get(&c.callee).into_iter().flatten())
                .filter_map(|((_, w), t)| match at(g, c, t)? {
                    At::Type(t) if !decided(&t, w) && names_any(&t, tparams(caller, outer)) => {
                        Some((t, w.clone()))
                    }
                    _ => None,
                })
                .collect();
            let mine = facts.entry(c.caller.clone()).or_default();
            for (t, w) in found {
                grew |= mine.insert((type_text(&t), w), t).is_none();
            }
        }
        if !grew {
            return facts;
        }
    }
}

/// The type argument of each call that a fact about a bare type parameter of `facts` holds of,
/// with the fact.
pub(crate) fn at_calls<'c, W: Clone + Ord>(
    g: &Globals,
    facts: &Facts<W>,
    calls: &'c [GenericCall],
) -> Vec<(&'c GenericCall, &'c TArg, W)> {
    let mut out = Vec::new();
    for c in calls {
        let Some((_, f, outer)) = g.body(&c.callee) else {
            continue;
        };
        let mut found: Vec<(usize, W)> = (facts.get(&c.callee).into_iter().flatten())
            .filter_map(|((p, w), _)| {
                Some((tparams(f, outer).position(|q| q.name == *p)?, w.clone()))
            })
            .collect();
        found.sort();
        out.extend(
            found
                .into_iter()
                .filter_map(|(i, w)| Some((c, c.targs.get(i)?.as_ref()?, w))),
        );
    }
    out
}

/// Calls where a fact's type nests past the instantiation bound (R772): the callee, the call's
/// span and its item.
pub(crate) type Deep = BTreeSet<(String, Span, String)>;

/// E017 at each call where a fact, `(callee, type)`, holds of an impl parameter the call does
/// not fix (#2775 item 4), and E275 where a fact's type nests past the instantiation bound
/// (R772): the call cannot say whether the fact is an error.
pub(crate) fn undecided(
    g: &Globals,
    source: (&str, &str),
    calls: &[GenericCall],
    facts: &[(&String, &Type)],
    mut deep: Deep,
    diags: &mut Vec<Diagnostic>,
    analysis: &mut Analysis,
) {
    let (file, src) = source;
    let mut unfixed = BTreeSet::new();
    let mut by_callee: HashMap<&str, Vec<&Type>> = HashMap::new();
    for (callee, t) in facts {
        by_callee.entry(callee).or_default().push(t);
    }
    for c in calls {
        let facts = by_callee
            .get(c.callee.as_str())
            .map_or(&[][..], Vec::as_slice);
        if !analysis.charge(c, facts.len().max(1)) {
            return;
        }
        for t in facts {
            match at(g, c, t) {
                Some(At::Unfixed(p)) => {
                    unfixed.insert((c.span, c.item.clone(), c.callee.clone(), p));
                }
                Some(At::Deep) => {
                    deep.insert((c.callee.clone(), c.span, c.item.clone()));
                }
                _ => {}
            }
        }
    }
    for (span, item, callee, p) in unfixed {
        let what = format!(
            "a fact about impl parameter `{p}` of `{callee}` at a call whose arguments' types do \
             not fix it (#2775 item 4)"
        );
        let msg = yan_diag::message("E017.unsupported", &[("what", &what)]);
        diags.push(error(file, src, &item, "E017", span, msg));
    }
    // Once per callee: each call of a cycle nests the same instances (R772).
    let mut said = HashSet::new();
    for (callee, span, item) in deep {
        if said.insert(callee.clone()) {
            let depth = DEPTH.to_string();
            let msg = yan_diag::message("E275", &[("name", &callee), ("depth", &depth)]);
            diags.push(error(file, src, &item, "E275", span, msg));
        }
    }
}

/// An auto trait that a body asks of a type built from its type parameters (6.4): Send of a value
/// it sends to another task, Sync of one it shares between tasks, and Freeze of one it shares
/// without `uses nondet` (R1041).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Trait {
    Send,
    Sync,
    Freeze,
}

/// E415, E417 or E709 at each call of a generic body that asks an auto trait of a type built from
/// its type parameters, where the type at the call's type arguments lacks it (6.4): R1040's one
/// computation decides it, the caller's own parameters having each until its own callers
/// instantiate them.
pub(crate) fn generic_asks(
    g: &Globals,
    file: &str,
    src: &str,
    asked: &Facts<Trait>,
    calls: &[GenericCall],
    diags: &mut Vec<Diagnostic>,
    analysis: &mut Analysis,
) {
    for c in calls {
        if !analysis.charge(c, 1 + asked.get(&c.callee).map_or(0, BTreeMap::len)) {
            return;
        }
        // One error per call, the first trait that one of the callee's types lacks there.
        let lacked = (asked.get(&c.callee).into_iter().flatten())
            .filter_map(|((_, a), t)| match at(g, c, t)? {
                At::Type(t) if lacks(g, *a, &t) => Some(*a),
                _ => None,
            })
            .min();
        let (code, msg) = match lacked {
            None => continue,
            Some(Trait::Send) => (
                "E415",
                yan_diag::message("E415.sends_value_type", &[("callee", &c.callee)]),
            ),
            Some(Trait::Sync) => (
                "E417",
                yan_diag::message("E417.shares_value_type", &[("callee", &c.callee)]),
            ),
            Some(Trait::Freeze) => (
                "E709",
                yan_diag::message("E709.shares_value_type", &[("callee", &c.callee)]),
            ),
        };
        diags.push(error(file, src, &c.item, code, c.span, msg));
    }
}

/// Whether `t`, a fact's type at a call, lacks the trait asked of it there: reported at that call,
/// not carried on (`forwarded`).
pub(crate) fn lacks(g: &Globals, asked: Trait, t: &Type) -> bool {
    let d = |n: &str| g.decl(n);
    match asked {
        Trait::Send => !auto_traits(&d, t).send,
        Trait::Sync => !auto_traits(&d, t).sync,
        Trait::Freeze => holds_mutex(&d, t),
    }
}

impl Dispatch {
    /// The type of the receiver, over the body's type parameters: a fact about them, which an
    /// instantiation that does not fix them cannot resolve (`undecided`).
    pub(crate) fn receiver(&self) -> &Type {
        &self.receiver
    }

    pub(crate) fn text(&self) -> String {
        let targs: Vec<String> = (self.targs.iter())
            .map(|a| match a {
                TArg::Type(t) => type_text(t),
                TArg::Nat(n) => n.clone(),
            })
            .collect();
        format!(
            "{} {} [{}]",
            self.name,
            type_text(&self.receiver),
            targs.join(", ")
        )
    }
}

impl Cx<'_, '_> {
    /// The type of each of `c`'s value arguments, when known.
    pub(crate) fn arg_types(&self, c: &Call) -> Vec<Option<&Type>> {
        (c.args.iter())
            .filter_map(|a| match a {
                Arg::Value(_, Atom::Name(n, _), _) => {
                    Some(self.env.get(n).and_then(|b| b.ty.as_ref()))
                }
                Arg::Value(_, Atom::Lit(..), _) | Arg::Place(..) => Some(None),
                Arg::Cap(..) => None,
            })
            .collect()
    }

    /// Records `c`, a call resolved to method body `key`, as an instantiation of its type
    /// parameters (#2758, #2775 item 4).
    pub(crate) fn instantiates(&mut self, key: &str, c: &Call) {
        let args = self.arg_types(c);
        if let Some(targs) = self.g.methods.call_targs(key, &c.targs, &args) {
            self.linear_targs(key, &targs, c.span);
            self.generic_calls.push((key.to_owned(), targs, c.span));
        }
    }

    /// Records `c`, a call through a bound, when the type of its receiver names a type parameter
    /// of this body: the instantiations of the body resolve it (#2775 item 1). A call on a `dyn`
    /// value is made where the value is coerced (`coerces`).
    pub(crate) fn dispatches(&mut self, c: &Call) {
        let Some(r) = self.receiver(c) else {
            return;
        };
        if matches!(r, Type::Dyn(_)) || !names_any(r, tparams(self.def, self.outer)) {
            return;
        }
        self.dispatches.push(Dispatch {
            name: c.path.join("."),
            receiver: r.clone(),
            targs: c.targs.clone(),
        });
    }

    /// The coercion at `at` of a value of type `from` to `dyn` trait `to` builds the vtable of
    /// `from` for the trait and its supertraits (R1004): a call of each of their methods on a
    /// receiver of type `from`, resolved here or, when `from` names a type parameter of this
    /// body, at its instantiations (#2775 item 1).
    pub(crate) fn coerces(&mut self, from: &Type, to: &Named, at: Span) {
        let g = self.g;
        let trs = g.with_supers(&to.path.join("."));
        let generic = names_any(from, tparams(self.def, self.outer));
        for tr in &trs {
            for m in g.methods.of_trait_named(tr) {
                let name = format!("{tr}.{m}");
                if generic {
                    self.dispatches.push(Dispatch {
                        name,
                        receiver: from.clone(),
                        targs: Vec::new(),
                    });
                } else if let Some(key) = g.methods.resolve(&g.module, &name, from)
                    && let Some(targs) = g.methods.call_targs(&key, &[], &[Some(from)])
                {
                    self.generic_calls.push((key, targs, at));
                }
            }
        }
    }

    /// This body sends a value of type `t` to another task at `at`, a channel payload or an
    /// actor message (6.4): E415 here when `t` is not Send by R1040's one computation with this
    /// body's type parameters counting as Send, so no instantiation makes it Send; otherwise,
    /// when `t` names one of them, a fact the calls that instantiate them decide
    /// (`generic_sends`). `Self` in an impl's body is the impl's for-type (R1216). Reported once
    /// per place: a one-way send's arguments cross in its tuple, and the handler call in its
    /// message, which the elaborator places at the same send (R813), takes them from it.
    pub(crate) fn sends(&mut self, t: &Type, at: Span) {
        let mut t = t.clone();
        subst::ty(&mut t, &self.g.methods.self_env(&self.key), &mut |_| {});
        if lacks(self.g, Trait::Send, &t) {
            if self.reported.insert(format!("send:{at:?}")) {
                self.err("E415", at, yan_diag::message("E415.not_send", &[]));
            }
        } else {
            self.asks(Trait::Send, &t);
        }
    }

    /// `t` with the types of its impl put in, where it names a type parameter of this body.
    pub(crate) fn open(&self, t: &Type) -> Option<Type> {
        let mut t = t.clone();
        subst::ty(&mut t, &self.g.methods.self_env(&self.key), &mut |_| {});
        names_any(&t, tparams(self.def, self.outer)).then_some(t)
    }

    /// Records that this body asks `a` of a value of type `t`, where the calls that instantiate it
    /// decide that (#4801).
    pub(crate) fn asks(&mut self, a: Trait, t: &Type) {
        if let Some(t) = self.open(t)
            && !self.asked.contains(&(a, t.clone()))
        {
            self.asked.push((a, t));
        }
    }

    /// `handler` is bound for the capability `cap`: its type implements the capability's trait
    /// ([`super::bounds`] decides it), and where tasks that run at once may share the capability
    /// (R342), it is Sync (E417).
    pub(crate) fn handles(&mut self, cap: &Type, handler: &Atom) {
        let Atom::Name(n, at) = handler else {
            return;
        };
        let held = self.env.get(n);
        if held.is_some_and(|b| b.kind == Kind::Cap) {
            return;
        }
        let t = match held {
            Some(b) => b.ty.clone(),
            None => self.module_name(n).and_then(super::ModuleName::ty),
        };
        let Some(t) = t else {
            return;
        };
        if let Type::Named(cap) = cap {
            self.handlers.push((cap.clone(), t.clone(), *at));
        }
        if !self.g.sharing.shared(cap) {
            return;
        }
        if lacks(self.g, Trait::Sync, &t) {
            let msg = yan_diag::message("E417.shared_handler", &[("cap", &type_text(cap))]);
            self.err("E417", *at, msg);
        }
        self.asks(Trait::Sync, &t);
    }

    /// The elements of a `par for` over values of type `t`, each lent to a task of its own while
    /// the collection is lent to all (R1574, R1575): Sync, or E417 at `at`, and Freeze without
    /// `uses nondet` (R1041), or E709.
    pub(crate) fn shares_items(&mut self, t: &Type, at: Span) {
        let nondet = self.has_nondet();
        let mut own = t.clone();
        subst::ty(&mut own, &self.g.methods.self_env(&self.key), &mut |_| {});
        if lacks(self.g, Trait::Sync, &own) {
            self.err("E417", at, yan_diag::message("E417.par_for_items", &[]));
        } else if !nondet && lacks(self.g, Trait::Freeze, &own) {
            self.err("E709", at, yan_diag::message("E709.par_for_items", &[]));
        }
        self.asks(Trait::Sync, t);
        if !nondet {
            self.asks(Trait::Freeze, t);
        }
    }
}

/// Bound calls as facts: each about the bare parameter it is made through (#2668).
pub(crate) fn bound_facts(
    calls: HashSet<(Name, BoundCall)>,
) -> BTreeMap<(String, BoundCall), Type> {
    calls
        .into_iter()
        .map(|(p, w)| {
            let t = param(&p);
            ((p, w), t)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    #[test]
    fn function_failure_types_count_towards_limits() {
        use super::*;
        let f = Type::Fn(yan_core::ast::FnType {
            par: false,
            once: false,
            uses: None,
            params: Vec::new(),
            ret: Box::new(param("Unit")),
            fail: Some(Box::new(Type::Tuple(vec![param("E"); SIZE]))),
        });
        assert!(!fits::<subst::Env>(&f, None, 0, &mut Work::new(SIZE)));
        assert!(fits::<subst::Env>(&f, None, 0, &mut Work::new(SIZE + 3)));
    }

    fn codes(body: &str, code: &str) -> Vec<u32> {
        let src =
            format!("module t\nrecord Cancelled {{}}\nrecord Box[T: Type] {{ v: T }}\n{body}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(
            d.is_empty(),
            "{:?}",
            d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
        );
        let mut out: Vec<u32> = super::super::check("t.yir", &src, &m.expect("parses"))
            .into_iter()
            .filter(|d| d.code == code)
            .map(|d| d.span.line)
            .collect();
        out.sort_unstable();
        out
    }

    /// #2775 item 2: a fact holds of the type a body sends, `Box[T]`, a tuple holding `T` or an
    /// impl body's `Self`, and is decided after substituting the call's type arguments, through
    /// a generic caller that passes its own parameter inside a type.
    #[test]
    fn a_fact_holds_of_a_type_built_from_a_parameter() {
        let src = "fn fwd[T: Type](inout tx: Sender[Box[T]], let v: Box[T]) -> Unit fail Cancelled {
    let c: Box[T] = copy v
    std.chan.sender.send[Box[T]](inout tx, sink c)?
    ret ()
}
fn pair[T: Type](inout tx: Sender[Tuple(T, i64)], let v: T) -> Unit fail Cancelled {
    let c: Tuple(T, i64) = (v, 1)
    std.chan.sender.send[Tuple(T, i64)](inout tx, sink c)?
    ret ()
}
fn outer[U: Type](inout tx: Sender[Tuple(Box[U], i64)], let b: Box[U]) -> Unit fail Cancelled {
    pair[Box[U]](inout tx, let b)?
    ret ()
}
trait Give {
    fn give(let self: Self, inout tx: Sender[Self]) -> Unit fail Cancelled
}
impl[T: Type] Give for Box[T] {
    fn give(let self: Box[T], inout tx: Sender[Box[T]]) -> Unit fail Cancelled {
        let c: Box[T] = copy self
        std.chan.sender.send[Self](inout tx, sink c)?
        ret ()
    }
}
fn main(inout tb: Sender[Box[Rc[i64]]], let b: Box[Rc[i64]], inout tp: Sender[Tuple(Box[Rc[i64]], i64)], inout tk: Sender[Box[i64]], let k: Box[i64]) -> Unit fail Cancelled {
    fwd[Rc[i64]](inout tb, let b)?
    fwd[i64](inout tk, let k)?
    outer[Rc[i64]](inout tp, let b)?
    give(let b, inout tb)?
    give(let k, inout tk)?
    ret ()
}
";
        assert_eq!(codes(src, "E415"), [29, 31, 32]);
    }

    /// #2775 item 1: a call through a bound is the call of the body the bound's parameter
    /// selects once instantiated, and a coercion to `dyn` calls each body of the trait for the
    /// value's type, directly or at the instantiation of a generic coercing body.
    #[test]
    fn a_dispatched_call_passes_on_its_facts() {
        let src = "record W { n: i64 }
record S[T: Type] { tx: Sender[T], v: T }
trait Put {
    fn put[A: Type](let self: Self, inout tx: Sender[A], let v: A) -> Unit fail Cancelled
}
impl Put for W {
    fn put[A: Type](let self: W, inout tx: Sender[A], let v: A) -> Unit fail Cancelled {
        let c: A = copy v
        std.chan.sender.send[A](inout tx, sink c)?
        ret ()
    }
}
fn thru[P: Type is Put](let p: P, inout tx: Sender[Rc[i64]], let r: Rc[i64]) -> Unit fail Cancelled {
    Put.put[Rc[i64]](let p, inout tx, let r)?
    ret ()
}
trait Push {
    fn push(let self: Self) -> Unit fail Cancelled
}
impl[T: Type] Push for S[T] {
    fn push(let self: S[T]) -> Unit fail Cancelled {
        var tx: Sender[T] = copy self.tx
        let v: T = copy self.v
        std.chan.sender.send[T](inout tx, sink v)?
        ret ()
    }
}
fn boxed[U: Type](let s: S[U]) -> Unit {
    let d: dyn Push = dyn copy s
    ret ()
}
fn main(let w: W, inout tx: Sender[Rc[i64]], let r: Rc[i64], let s: S[Rc[i64]], let k: S[i64]) -> Unit fail Cancelled {
    thru[W](let w, inout tx, let r)?
    let d: dyn Push = dyn copy s
    let e: dyn Push = dyn copy k
    boxed[Rc[i64]](let s)
    boxed[i64](let k)
    ret ()
}
";
        assert_eq!(codes(src, "E415"), [36, 37, 39]);
    }

    /// #2775 item 4: an impl parameter the receiver's type does not fix is fixed by another
    /// argument's type, and is E017 at a call where no argument's type fixes it. The binder of a
    /// tuple pattern has the element's type (#2793 item 3), and so does the binder of a slice
    /// pattern (RFC 0233 D1), so a call on either is decided and none is E017.
    #[test]
    fn an_impl_parameter_is_fixed_by_any_argument_or_is_e017() {
        let src = "record S[T: Type] { tx: Sender[T], v: T }
trait Push {
    fn push(let self: Self) -> Unit fail Cancelled
    fn put(let self: Self, let w: Self) -> Unit fail Cancelled
}
impl[T: Type] Push for S[T] {
    fn push(let self: S[T]) -> Unit fail Cancelled {
        var tx: Sender[T] = copy self.tx
        let v: T = copy self.v
        std.chan.sender.send[T](inout tx, sink v)?
        ret ()
    }
    fn put(let self: S[T], let w: S[T]) -> Unit fail Cancelled {
        var tx: Sender[T] = copy self.tx
        let v: T = copy w.v
        std.chan.sender.send[T](inout tx, sink v)?
        ret ()
    }
}
fn main(let p: Tuple(S[Rc[i64]], i64), let q: S[Rc[i64]]) -> Unit fail Cancelled {
    jp k() { ret () }
    match p {
        (s, n) => {
            S.put(let s, let q)?
            S.push(let s)?
            jump k()
        }
    }
}
fn other(let q: S[Rc[i64]], let xs: List[S[Rc[i64]]]) -> Unit fail Cancelled {
    jp k() { ret () }
    match xs {
        [s, ..] => {
            S.put(let s, let q)?
            S.push(let s)?
            jump k()
        }
        _ => {
            jump k()
        }
    }
}
";
        assert_eq!(codes(src, "E415"), [27, 28, 37, 38]);
        assert!(codes(src, "E017").is_empty());
    }

    /// Impls whose for-types share a head share a body key (RFC 0114 D4): the receiver's type
    /// picks the impl whose for-type it is an instance of, so its parameter is fixed.
    #[test]
    fn a_receiver_picks_among_impls_that_share_a_head() {
        let src = "record Tag {}
record K[A: Type, V: Type] { a: A, tx: Sender[V], v: V }
trait Push {
    fn push(let self: Self) -> Unit fail Cancelled
}
impl[V: Type] Push for K[Tag, V] {
    fn push(let self: K[Tag, V]) -> Unit fail Cancelled {
        var tx: Sender[V] = copy self.tx
        let v: V = copy self.v
        std.chan.sender.send[V](inout tx, sink v)?
        ret ()
    }
}
impl[V: Type] Push for K[i64, V] {
    fn push(let self: K[i64, V]) -> Unit fail Cancelled {
        ret ()
    }
}
fn main(let k: K[Tag, Rc[i64]], let j: K[Tag, i64]) -> Unit fail Cancelled {
    K.push(let k)?
    K.push(let j)?
    ret ()
}
";
        assert_eq!(codes(src, "E415"), [23]);
        assert!(codes(src, "E017").is_empty());
    }

    /// #2793 items 1 and 2: a call on a type whose impl takes the trait's default body is a call
    /// of that body, `Trait.m`, directly or through a bound; the body's `Self` is the receiver's
    /// type and the trait's parameters are the impl's arguments.
    #[test]
    fn a_call_that_reaches_a_default_body_passes_on_its_facts() {
        let src = "record W { n: i64 }
record H { r: Rc[i64] }
trait Put {
    fn put[A: Type](let self: Self, inout tx: Sender[A], let v: A) -> Unit fail Cancelled {
        let c: A = copy v
        std.chan.sender.send[A](inout tx, sink c)?
        ret ()
    }
    fn me(let self: Self, inout tx: Sender[Self]) -> Unit fail Cancelled {
        let c: Self = copy self
        std.chan.sender.send[Self](inout tx, sink c)?
        ret ()
    }
}
impl Put for W {}
impl Put for H {}
trait Give[A: Type] {
    fn give(let self: Self, inout tx: Sender[A], let v: A) -> Unit fail Cancelled {
        let c: A = copy v
        std.chan.sender.send[A](inout tx, sink c)?
        ret ()
    }
}
impl Give[Rc[i64]] for W {}
impl Give[i64] for H {}
fn thru[P: Type is Put](let p: P, inout tx: Sender[Rc[i64]], let r: Rc[i64]) -> Unit fail Cancelled {
    Put.put[Rc[i64]](let p, inout tx, let r)?
    ret ()
}
fn main(let w: W, let h: H, inout tx: Sender[Rc[i64]], let r: Rc[i64], inout tw: Sender[W], inout th: Sender[H], inout ti: Sender[i64]) -> Unit fail Cancelled {
    Put.put[Rc[i64]](let w, inout tx, let r)?
    thru[W](let w, inout tx, let r)?
    Put.me(let w, inout tw)?
    Put.me(let h, inout th)?
    Give.give(let w, inout tx, let r)?
    Give.give(let h, inout ti, let 1)?
    ret ()
}
";
        assert_eq!(codes(src, "E415"), [34, 35, 37, 38]);
        assert!(codes(src, "E017").is_empty());
    }

    /// #2793 item 4: impls whose for-types share a head key each body by its own for-type, so a
    /// fact of one body is not checked at a call of the other, and a parameter named otherwise
    /// in each impl is fixed by the receiver's type.
    #[test]
    fn impls_that_share_a_head_keep_their_own_facts() {
        let src = "record Tag {}
record K[A: Type, V: Type] { a: A, tx: Sender[V], v: V }
trait Push {
    fn push(let self: Self) -> Unit fail Cancelled
}
impl[V: Type] Push for K[Tag, V] {
    fn push(let self: K[Tag, V]) -> Unit fail Cancelled {
        ret ()
    }
}
impl[U: Type] Push for K[i64, U] {
    fn push(let self: K[i64, U]) -> Unit fail Cancelled {
        var tx: Sender[U] = copy self.tx
        let v: U = copy self.v
        std.chan.sender.send[U](inout tx, sink v)?
        ret ()
    }
}
fn main(let k: K[Tag, Rc[i64]], let j: K[i64, Rc[i64]]) -> Unit fail Cancelled {
    K.push(let k)?
    K.push(let j)?
    Push.push(let k)?
    Push.push(let j)?
    ret ()
}
";
        assert_eq!(codes(src, "E415"), [24, 26]);
        assert!(codes(src, "E017").is_empty());
    }

    /// A body that instantiates itself at a growing type nests past R772's bound: E275 once, and
    /// the check ends.
    #[test]
    fn polymorphic_recursion_is_e275() {
        let src = "fn rec[T: Type](inout tx: Sender[T], inout tb: Sender[Box[T]], let v: T) -> Unit fail Cancelled {
    let c: T = copy v
    std.chan.sender.send[T](inout tx, sink c)?
    let b: Box[T] = Box[T] { v: v }
    var t2: Sender[Box[Box[T]]] = std.chan.sender.never[Box[Box[T]]]()
    rec[Box[T]](inout tb, inout t2, let b)?
    ret ()
}
";
        assert_eq!(codes(src, "E275"), [9]);
    }
}
