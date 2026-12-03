//! Impl methods and trait default bodies as call-graph nodes (#2739). Each body enters
//! `yan_callgraph::Graph` under the key a call resolves to: `Type.m` for a method of an impl
//! for `Type` (the interpreter's key for the same body), `Trait.m` for a trait's default body.
//! A call the elaborator resolved (`W.work(..)`), or whose receiver has a module type with that
//! method, is a `Call` edge to one key. A call through a bound or a `dyn` value has no static
//! target: it is a `Dyn` edge to every body of that method the module has (class hierarchy
//! analysis), which E714 and E318 follow and E602 does not (decision #2747).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::{Cx, Edge, base, type_text, value_text};
use yan_core::ast::{Arg, Atom, Call, FnDef, Impl, Item, ItemKind, Kind, Param, TArg, TParam};
use yan_core::ast::{Trait, Type};
use yan_core::subst;

/// The module's method bodies by key, and which bodies a method name can reach.
#[derive(Default)]
pub(crate) struct Methods<'m> {
    /// Each body by its graph key, in key order.
    pub defs: BTreeMap<String, &'m FnDef>,
    /// The impl that holds each impl body, by the body's key (#2757).
    impls: HashMap<String, &'m Impl>,
    /// A method's name to its bodies: the trait it belongs to, if any, and the body's key.
    by_name: HashMap<String, Vec<(Option<String>, String)>>,
}

/// A method call as the checks see it.
pub(crate) struct Sig<'m> {
    /// The callee's name in diagnostics: the body's key, or `Trait.m` for a dispatched call.
    pub name: String,
    /// The body whose signature the call's arguments are checked against (#2748).
    pub body: &'m FnDef,
    /// The call's result type, when the signature below names none of its parameters (#2757).
    pub ret: Option<String>,
    /// The signature the call's failure (E310, `try`) and `become` (E271) are checked against
    /// (#2757): generic in what the call leaves unknown, and absent when its `fail` names that.
    pub callee: Option<FnDef>,
}

/// The graph key of method `f` of an impl for `for_ty`.
pub(crate) fn impl_key(for_ty: &Type, f: &FnDef) -> String {
    let ty = base(for_ty).map_or_else(|| type_text(for_ty), str::to_owned);
    format!("{ty}.{}", f.path.join("."))
}

impl<'m> Methods<'m> {
    pub(crate) fn new(items: &'m [Item]) -> Self {
        let mut m = Methods::default();
        for it in items {
            match &it.kind {
                ItemKind::Impl(i) => {
                    let tr = i.trait_.path.join(".");
                    for f in &i.fns {
                        let key = impl_key(&i.for_ty, f);
                        m.impls.insert(key.clone(), i);
                        m.add((!tr.is_empty()).then(|| tr.clone()), key, f);
                    }
                }
                ItemKind::Trait(t) => {
                    let tr = t.path.join(".");
                    for f in t.sigs.iter().filter(|f| f.body.is_some()) {
                        m.add(Some(tr.clone()), format!("{tr}.{}", f.path.join(".")), f);
                    }
                }
                _ => {}
            }
        }
        m
    }

    fn add(&mut self, tr: Option<String>, key: String, f: &'m FnDef) {
        let name = f.path.join(".");
        self.by_name
            .entry(name)
            .or_default()
            .push((tr, key.clone()));
        self.defs.insert(key, f);
    }

    /// The bodies a call of `name` reaches, and how; `receiver` is the type of its receiver
    /// (R1343: its first value argument) when known. `module` is stripped from a qualified name.
    pub(crate) fn targets(
        &self,
        module: &str,
        name: &str,
        receiver: Option<&Type>,
    ) -> Vec<(String, Edge)> {
        let (name, qual, m) = split(module, name);
        let Some(bodies) = self.by_name.get(m) else {
            return Vec::new();
        };
        let is_trait = |q: &str| bodies.iter().any(|(t, _)| t.as_deref() == Some(q));
        match qual {
            // `W.work`: the elaborator resolved the call to the impl for `W`.
            Some(q) if !is_trait(q) => {
                return self
                    .defs
                    .contains_key(name)
                    .then(|| (name.to_owned(), Edge::Call))
                    .into_iter()
                    .collect();
            }
            _ => {}
        }
        // `work(let x)` or `Work.work(let x)`: dispatched on the receiver.
        let of_trait = |t: &Option<String>| qual.is_none() || t.as_deref() == qual;
        if let Some(key) = receiver
            .and_then(base)
            .map(|b| format!("{b}.{m}"))
            .filter(|k| bodies.iter().any(|(t, b)| b == k && of_trait(t)))
        {
            return vec![(key, Edge::Call)];
        }
        bodies
            .iter()
            .filter(|(t, _)| of_trait(t))
            .map(|(_, k)| (k.clone(), Edge::Dyn))
            .collect()
    }

    /// The signature a call's arguments are checked against, with the name a diagnostic gives
    /// the callee (#2748), and the signature its result and failure are typed by (#2757). A call
    /// resolved to one body is checked against that body, typed with R1216's substitutions: the
    /// for-type for `Self`, the impl's associated types for `Self.A`, and for the impl's type
    /// parameters the arguments the type of the call's receiver (R1343), `receiver`, gives them.
    ///
    /// A dispatched call of a method of a trait of the module is checked against the trait's
    /// signature, `Trait.m` by name, which carries the `cap` parameters of its `uses` as every
    /// body of it does (R1216, #2759), so a call through a bound checks with no impl in the
    /// module; its result and failure are that signature's, whose `Self` is the unknown type of
    /// the receiver. The trait is the one the call names, or else the one all its bodies belong
    /// to. A trait declared outside the module has no signature here, so the call's arguments
    /// are checked against one of its bodies (an impl's before the trait's default) and its
    /// result is not typed; a dispatched call whose bodies belong to no trait, or to several, has
    /// no one signature unless it has one body.
    pub(crate) fn signature(
        &self,
        module: &str,
        name: &str,
        targets: &[(String, Edge)],
        receiver: Option<&Type>,
        traits: &HashMap<String, &'m Trait>,
    ) -> Option<Sig<'m>> {
        if let [(key, Edge::Call), ..] = targets {
            let body = *self.defs.get(key)?;
            let typed = self.of_impl(key, body, receiver);
            return Some(Sig::new(key.clone(), body, typed));
        }
        let (_, qual, m) = split(module, name);
        let keys: BTreeSet<&String> = targets.iter().map(|(k, _)| k).collect();
        let trs: BTreeSet<Option<&str>> = (self.by_name.get(m).into_iter().flatten())
            .filter(|(_, k)| keys.contains(k))
            .map(|(t, _)| t.as_deref())
            .collect();
        let sole = (trs.len() == 1).then(|| trs.first().copied().flatten());
        let tr = qual.filter(|q| traits.contains_key(*q)).or(sole.flatten());
        let declared = tr.and_then(|tr| {
            let t = traits.get(tr)?;
            Some((t, tr, t.sigs.iter().find(|f| f.path == [m])?))
        });
        if let Some((t, tr, f)) = declared {
            return Some(Sig::new(format!("{tr}.{m}"), f, Some(of_trait(t, f))));
        }
        let (first, _) = targets.first()?;
        let (name, tr) = match trs.into_iter().collect::<Vec<_>>()[..] {
            [Some(tr)] => (format!("{tr}.{m}"), Some(tr)),
            [None] if keys.len() == 1 => (first.clone(), None),
            _ => return None,
        };
        let key = keys.into_iter().find(|k| **k != name).unwrap_or(first);
        let body = *self.defs.get(key)?;
        // A trait outside the module: its signature is not here to type the call by.
        let typed = tr
            .is_none()
            .then(|| self.of_impl(key, body, receiver))
            .flatten();
        Some(Sig::new(name, body, typed))
    }

    /// The signature of impl body `key` with R1216's substitutions, generic in the impl's type
    /// parameters the receiver's type does not fix.
    fn of_impl(&self, key: &str, f: &FnDef, receiver: Option<&Type>) -> Option<FnDef> {
        let i = self.impls.get(key)?;
        let mut env = subst::Env::new();
        if let Some(r) = receiver
            && !subst::matches(&i.for_ty, r, &i.tparams, &mut env)
        {
            env.clear();
        }
        let mut for_ty = i.for_ty.clone();
        subst::ty(&mut for_ty, &env, &mut |_| {});
        env.insert("Self".to_owned(), TArg::Type(for_ty));
        for (a, t) in &i.assoc {
            let mut t = t.clone();
            subst::ty(&mut t, &env, &mut |_| {});
            env.insert(format!("Self.{a}"), TArg::Type(t));
        }
        let open = i.tparams.iter().filter(|p| !env.contains_key(&p.name));
        Some(generic(f, &env, open.cloned()))
    }
}

/// The signature of trait `t`'s method `m`, generic in `Self` and the trait's own parameters: a
/// dispatched call does not know which body runs.
fn of_trait(t: &Trait, f: &FnDef) -> FnDef {
    let this = TParam {
        comptime: false,
        name: "Self".to_owned(),
        kind: Kind::Type,
        bounds: Vec::new(),
    };
    let open = std::iter::once(this).chain(t.tparams.iter().cloned());
    generic(f, &subst::Env::new(), open)
}

/// `f`'s signature with `env` substituted, generic in its own type parameters and in each of
/// `open` it still names; without contracts or body.
fn generic(f: &FnDef, env: &subst::Env, open: impl Iterator<Item = TParam>) -> FnDef {
    let ty = |t: &Type| {
        let mut t = t.clone();
        subst::ty(&mut t, env, &mut |_| {});
        t
    };
    let params: Vec<Param> = (f.params.iter())
        .map(|p| match p {
            Param::Value {
                comptime,
                conv,
                name,
                ty: t,
            } => Param::Value {
                comptime: *comptime,
                conv: *conv,
                name: name.clone(),
                ty: ty(t),
            },
            Param::Cap { .. } => p.clone(),
        })
        .collect();
    let (ret, fail) = (ty(&f.ret), f.fail.as_ref().map(ty));
    let types: Vec<&Type> = (params.iter())
        .filter_map(|p| match p {
            Param::Value { ty, .. } => Some(ty),
            Param::Cap { .. } => None,
        })
        .chain([&ret])
        .chain(&fail)
        .collect();
    let named = |p: &TParam| types.iter().any(|t| subst::names(t, &p.name));
    let tparams = f
        .tparams
        .iter()
        .cloned()
        .chain(open.filter(named))
        .collect();
    FnDef {
        vis: f.vis,
        is_unsafe: f.is_unsafe,
        path: f.path.clone(),
        name_span: f.name_span,
        tparams,
        params,
        ret,
        from: f.from.clone(),
        fail,
        contracts: Vec::new(),
        body: None,
    }
}

impl<'m> Sig<'m> {
    fn new(name: String, body: &'m FnDef, typed: Option<FnDef>) -> Self {
        let free = |t: &Type, f: &FnDef| !f.tparams.iter().any(|p| subst::names(t, &p.name));
        let ret = (typed.as_ref())
            .filter(|f| free(&f.ret, f))
            .map(|f| value_text(&f.ret));
        let callee = typed.filter(|f| f.fail.as_ref().is_none_or(|t| free(t, f)));
        Sig {
            name,
            body,
            ret,
            callee,
        }
    }
}

/// A call's name without `module`, and that name as the trait or type that qualifies it, if
/// any, and the method's name.
fn split<'n>(module: &str, name: &'n str) -> (&'n str, Option<&'n str>, &'n str) {
    let name = (name.strip_prefix(module))
        .and_then(|n| n.strip_prefix('.'))
        .unwrap_or(name);
    match name.rsplit_once('.') {
        Some((q, m)) => (name, Some(q), m),
        None => (name, None, name),
    }
}

impl<'m> Cx<'_, 'm> {
    /// The type of `c`'s receiver (R1343), when known.
    fn receiver(&self, c: &Call) -> Option<&Type> {
        match yan_core::trait_call::receiver(&c.args) {
            Some(Arg::Value(_, Atom::Name(n, _), _)) => self.env.get(n).and_then(|b| b.ty.as_ref()),
            _ => None,
        }
    }

    /// The method bodies `c` reaches (#2739).
    pub(crate) fn method_targets(&self, c: &Call) -> Vec<(String, Edge)> {
        self.g
            .methods
            .targets(&self.g.module, &c.path.join("."), self.receiver(c))
    }

    /// Records the edges of a call of a method body, and its task roots in a `par` branch.
    /// Gives how the call is checked: its arguments (#2748), its result and failure (#2757).
    pub(crate) fn method_call(&mut self, c: &Call) -> Option<Sig<'m>> {
        let targets = self.method_targets(c);
        for (key, edge) in &targets {
            if self.task_depth > 0 {
                self.task_calls.insert(key.clone());
            }
            let edge = if *edge == Edge::Call {
                self.edge
            } else {
                *edge
            };
            self.callees.insert((key.clone(), edge));
        }
        let (name, receiver) = (c.path.join("."), self.receiver(c));
        let module = &self.g.module;
        (self.g.methods).signature(module, &name, &targets, receiver, &self.g.traits)
    }
}

#[cfg(test)]
mod tests {
    fn codes(body: &str, release: bool, code: &str) -> Vec<u32> {
        let src = format!("module t\n{body}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(
            d.is_empty(),
            "{:?}",
            d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
        );
        let mut out: Vec<u32> = super::super::check_in("t.yir", &src, &m.expect("parses"), release)
            .into_iter()
            .filter(|d| d.code == code)
            .map(|d| d.span.line)
            .collect();
        out.sort_unstable();
        out
    }

    /// `leaf` holds an initializer that prints (line 11 after the module line); `W.work` and `Box.work` call it.
    const TYPES: &str = "fn init(cap io: Io) -> i64 {
    std.io.print(cap io, let \"init\")
    ret 1
}
fn leaf(cap io: Io, let o: Once[i64]) -> i64 {
    let f: Fn() -> i64 = fn []() -> i64 {
        let v: i64 = init(cap io)
        ret v
    }
    let r: i64 = std.sync.once.get_or_init[i64](let o, let f)
    ret r
}
record W { n: i64 }
record Box[T: Type] { v: T }
trait Work {
    fn work(let self: Self, let o: Once[i64]) -> Unit
}
impl Work for W {
    fn work(cap io: Io, let self: W, let o: Once[i64]) -> Unit {
        let r: i64 = leaf(cap io, let o)
        ret ()
    }
}
impl[T: Type] Work for Box[T] {
    fn work(cap io: Io, let self: Box[T], let o: Once[i64]) -> Unit {
        let r: i64 = leaf(cap io, let o)
        ret ()
    }
}
";

    fn in_par(setup: &str, call: &str) -> String {
        format!(
            "{TYPES}fn main(cap io: Io) -> Unit {{
    let o: Once[i64] = std.sync.once.Once[i64]()
{setup}    par {{
        {{
            {call}
        }}
        {{
            std.io.print(cap io, let \"b\")
        }}
    }}
    ret ()
}}
"
        )
    }

    #[test]
    fn a_call_resolves_to_one_body_or_dispatches_to_each() {
        use super::{Edge, Methods};
        use yan_core::ast::{Named, Type};
        let src = format!("module t\n{TYPES}");
        let m = yan_core::parse("t.yir", &src).0.expect("parses");
        let ms = Methods::new(&m.items);
        let ty = |n: &str| {
            Type::Named(Named {
                path: vec![n.to_owned()],
                args: Vec::new(),
            })
        };
        let call = |k: &str| vec![(k.to_owned(), Edge::Call)];
        assert_eq!(ms.targets("t", "W.work", None), call("W.work"));
        assert_eq!(ms.targets("t", "t.Box.work", None), call("Box.work"));
        assert_eq!(ms.targets("t", "work", Some(&ty("Box"))), call("Box.work"));
        assert_eq!(ms.targets("t", "Work.work", Some(&ty("W"))), call("W.work"));
        let mut dyns = ms.targets("t", "Work.work", Some(&ty("T")));
        dyns.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        let each = [("Box.work", Edge::Dyn), ("W.work", Edge::Dyn)];
        assert_eq!(dyns, each.map(|(k, e)| (k.to_owned(), e)));
        assert!(ms.targets("t", "V.work", None).is_empty());
        assert!(ms.targets("t", "leaf", None).is_empty());
    }

    #[test]
    fn a_task_reaches_an_initializer_through_a_method() {
        let w = "    let w: W = W { n: 1 }\n";
        let resolved = in_par(w, "W.work(cap io, let w, let o)");
        assert_eq!(codes(&resolved, false, "E714"), [11]);
        // A generic receiver's call is dispatched on its type, `Box.work`.
        let b = "    let b: Box[i64] = Box[i64] { v: 1 }\n";
        let dispatched = in_par(b, "work(cap io, let b, let o)");
        assert_eq!(codes(&dispatched, false, "E714"), [11]);
    }

    #[test]
    fn a_call_through_a_bound_reaches_every_body_of_the_method() {
        let src = format!(
            "{TYPES}fn run[T: Type is Work](cap io: Io, let x: T, let o: Once[i64]) -> Unit {{
    Work.work(cap io, let x, let o)
    ret ()
}}
fn main(cap io: Io) -> Unit {{
    let o: Once[i64] = std.sync.once.Once[i64]()
    let w: W = W {{ n: 1 }}
    par {{
        {{
            run[W](cap io, let w, let o)
        }}
        {{
            std.io.print(cap io, let \"b\")
        }}
    }}
    ret ()
}}
"
        );
        assert_eq!(codes(&src, false, "E714"), [11]);
    }

    #[test]
    fn a_method_called_outside_every_task_is_not_checked() {
        let src = format!(
            "{TYPES}fn main(cap io: Io) -> Unit {{
    let o: Once[i64] = std.sync.once.Once[i64]()
    let w: W = W {{ n: 1 }}
    W.work(cap io, let w, let o)
    W.work(cap io, let w, let o)
    ret ()
}}
"
        );
        assert!(codes(&src, false, "E714").is_empty());
    }

    /// `Twice.twice` takes a `par` closure; `W.twice` runs it in two branches (#2748).
    const TWICE: &str = "trait Twice {
    fn twice(let self: Self, let f: par Fn() -> i64) -> i64
}
impl Twice for W {
    fn twice(let self: W, let f: par Fn() -> i64) -> i64 {
        par {
            { let a: i64 = f() }
            { let b: i64 = f() }
        }
        ret 0
    }
}
fn run[T: Type is Twice](let x: T, let g: par Fn() -> i64) -> i64 {
    let r: i64 = Twice.twice(let x, let g)
    ret r
}
";

    #[test]
    fn a_closure_passed_to_a_par_parameter_of_a_method_runs_in_tasks() {
        // The closure reaches `leaf`'s printing initializer only through the method's `par` parameter.
        let src = format!(
            "{TYPES}{TWICE}fn main(cap io: Io) -> Unit {{
    let o: Once[i64] = std.sync.once.Once[i64]()
    let w: W = W {{ n: 1 }}
    let g: par Fn() -> i64 = fn [let o]() -> i64 {{
        let r: i64 = leaf(cap io, let o)
        ret r
    }}
    let x: i64 = W.twice(let w, let g)
    ret ()
}}
"
        );
        assert_eq!(codes(&src, false, "E714"), [11]);
        let dispatched = src.replace("W.twice(let w, let g)", "run[W](let w, let g)");
        assert_eq!(codes(&dispatched, false, "E714"), [11]);
    }

    #[test]
    fn a_par_argument_of_a_method_is_sync_by_its_captures() {
        let src = format!(
            "{TYPES}{TWICE}fn g(let c: Cell[i64]) -> i64 {{
    let w: W = W {{ n: 1 }}
    let h: par Fn() -> i64 = fn [let c]() -> i64 {{
        let y: i64 = std.sync.cell.get[i64](let c)
        ret y
    }}
    let a: i64 = W.twice(let w, let h)
    let b: i64 = Twice.twice(let w, let h)
    let r: i64 = add_checked_i64(let a, let b)
    ret r
}}
"
        );
        // Lines 53 and 54: the resolved call and the call dispatched on `w`'s type.
        assert_eq!(codes(&src, false, "E417"), [53, 54]);
    }

    #[test]
    fn a_method_call_is_checked_against_its_signature() {
        let src = "record W { n: i64 }
trait Apply {
    fn apply(let self: Self, let f: Fn() -> i64) -> i64
}
impl Apply for W {
    fn apply(let self: W, let f: Fn() -> i64) -> i64 {
        let r: i64 = f()
        ret r
    }
}
trait Say {
    fn say(cap io: Io, let self: Self, let n: i64) -> i64
}
impl Say for W {
    fn say(cap io: Io, let self: W, let n: i64) -> i64 {
        std.io.print(cap io, let \"x\")
        ret n
    }
}
fn run[T: Type is Say](cap io: Io, let t: T) -> i64 {
    let a: i64 = Say.say(cap io, let t, let 1)
    let b: i64 = Say.say(let t)
    ret a
}
fn main(cap io: Io) -> i64 {
    let w: W = W { n: 1 }
    let f: Fn() -> i64 = fn [let io]() -> i64 {
        std.io.print(cap io, let \"y\")
        ret 1
    }
    let a: i64 = W.apply(let w, let f)
    let b: i64 = W.say(cap io, let w, let 2)
    let c: i64 = W.say(cap io, let w, let io)
    let d: i64 = W.say(let w)
    ret a
}
";
        // The closure captures `io`, which `W.apply` does not declare.
        assert_eq!(codes(src, false, "E301"), [32]);
        assert_eq!(codes(src, false, "E306"), [34]);
        // A dispatched call is checked against the trait's signature, which carries the `cap`
        // parameters of its `uses` (#2759): `Say.say(cap io, ..)` takes three.
        assert_eq!(codes(src, false, "E202"), [23, 35]);
    }

    /// With no impl in the module, a call through a bound is checked against the trait's
    /// signature (#2759): its capabilities and its parameters' closures.
    #[test]
    fn a_dispatched_call_is_checked_against_the_traits_signature() {
        let src = "trait Say {
    fn say(cap io: Io, let self: Self, let n: i64) -> i64
    fn apply(let self: Self, let f: Fn() -> i64) -> i64
}
fn run[T: Type is Say](cap io: Io, let t: T) -> i64 {
    let a: i64 = Say.say(cap io, let t, let 1)
    let b: i64 = Say.say(let t, let 1)
    let f: Fn() -> i64 = fn [let io]() -> i64 {
        std.io.print(cap io, let \"y\")
        ret 1
    }
    let c: i64 = Say.apply(let t, let f)
    ret a
}
";
        assert_eq!(codes(src, false, "E202"), [8]);
        assert_eq!(codes(src, false, "E301"), [13]);
    }

    /// Methods whose results and failures #2757 types: `W.get` through an associated type,
    /// `get` of a generic impl, `W.dup` through `Self`, `W.parse` with a `fail`.
    const TYPED: &str = "record ParseErr { code: i64 }
record AppErr { code: i64 }
record W { n: i64 }
record Box[T: Type] { v: T }
trait Get {
    type Out
    fn get(let self: Self) -> Self.Out
}
impl Get for W {
    type Out = i64
    fn get(let self: Self) -> Self.Out {
        ret 1
    }
}
impl[T: Type] Get for Box[T] {
    type Out = T
    fn get(let self: Box[T]) -> T {
        let v: T = self.v
        ret v
    }
}
trait Dup {
    fn dup(let self: Self) -> Self
    fn n(let self: Self) -> i64
}
impl Dup for W {
    fn dup(let self: Self) -> Self {
        ret self
    }
    fn n(let self: W) -> i64 {
        ret 1
    }
}
trait Parse {
    fn parse(let self: Self, let x: i64) -> i64 fail ParseErr
}
impl Parse for W {
    fn parse(let self: W, let x: i64) -> i64 fail ParseErr {
        ret x
    }
}
";

    #[test]
    fn a_method_call_is_typed_by_its_signature() {
        let src = format!(
            "{TYPED}fn ok(let w: W, let b: Box[i64]) -> i64 fail ParseErr {{
    let a: i64 = W.get(let w)
    let c: i64 = get(let b)
    let d: W = W.dup(let w)
    let e: i64 = W.parse(let w, let 1)?
    ret a
}}
fn bad(let w: W, let b: Box[i64]) -> i64 fail AppErr {{
    let a: Str = W.get(let w)
    let c: Str = get(let b)
    let d: Str = W.dup(let w)
    let e: i64 = W.parse(let w, let 1)?
    ret 0
}}
fn open[T: Type](let b: Box[T]) -> T {{
    let v: T = get(let b)
    ret v
}}
fn bound[T: Type is Dup, U: Type is Get](let x: T, let y: U) -> Unit {{
    let a: Str = Dup.dup(let x)
    let b: Str = Get.get(let y)
    let c: Str = Dup.n(let x)
    ret ()
}}
fn dynamic(let x: dyn Dup) -> Unit {{
    let c: Str = Dup.n(let x)
    ret ()
}}
"
        );
        // `bad`: `Self.Out` is `i64` for `W`, `T` is `i64` for `Box[i64]`, `Self` is `W` (R1216).
        // `bound` and `dynamic`: a dispatched call's result is known only where it names no
        // `Self`, so only `Dup.n`'s is.
        assert_eq!(codes(&src, false, "E201"), [51, 52, 53, 64, 68]);
        assert_eq!(codes(&src, false, "E310"), [54]);
        assert!(codes(&src, false, "E200").is_empty());
    }

    #[test]
    fn a_method_call_takes_try_and_become_checks() {
        let src = format!(
            "{TYPED}fn t(let w: W) -> Unit {{
    let r: Result[i64, ParseErr] = try W.parse(let w, let 1)
    let s: Result[i64, AppErr] = try W.parse(let w, let 2)
    let x: bool = std.result.is_ok[i64, ParseErr](let r)
    let y: bool = std.result.is_ok[i64, AppErr](let s)
    ret ()
}}
fn same(let w: W, let n: i64) -> i64 fail ParseErr {{
    become W.parse(let w, let n)
}}
fn other(let w: W) -> i64 {{
    become W.n(let w)
}}
fn differs(let w: W, let n: i64) -> i64 {{
    become W.parse(let w, let n)
}}
"
        );
        assert_eq!(codes(&src, false, "E201"), [45]);
        assert_eq!(codes(&src, false, "E271"), [57]);
        assert!(codes(&src, false, "E200").is_empty());
    }

    #[test]
    fn recursion_through_a_method_needs_decreases_but_dispatch_is_not_recursion() {
        let src = "record W { n: i64 }
trait Step {
    fn step(let self: Self, let k: i64) -> i64
}
impl Step for W {
    fn step(let self: W, let k: i64) -> i64 {
        let r: i64 = f(let k)
        ret r
    }
}
fn f(let k: i64) -> i64
    requires ge_i64(let k, let 0)
{
    let w: W = W { n: 1 }
    let r: i64 = W.step(let w, let k)
    ret r
}
record V { n: i64 }
impl Step for V {
    fn step(let self: V, let k: i64) -> i64 {
        let r: i64 = g[V](let self)
        ret r
    }
}
fn g[T: Type is Step](let x: T) -> i64 {
    let r: i64 = Step.step(let x, let 1)
    ret r
}
";
        // `W.step` and `f` call each other; `g` and `V.step` meet only through `g`'s dispatched
        // call, which is not a cycle through function bodies.
        assert_eq!(codes(src, false, "E602"), [7, 12]);
    }

    #[test]
    fn release_reaches_toolchain_through_a_method() {
        let src = "record W { n: i64 }
trait Ask {
    fn ask(let self: Self) -> i64
}
impl Ask for W {
    fn ask(cap toolchain: Toolchain, let self: W) -> i64 {
        ret 0
    }
}
fn main(cap toolchain: Toolchain) -> i64 {
    let w: W = W { n: 1 }
    let n: i64 = W.ask(cap toolchain, let w)
    ret n
}
";
        assert_eq!(codes(src, true, "E318"), [7, 11]);
        assert!(codes(src, false, "E318").is_empty());
    }
}
