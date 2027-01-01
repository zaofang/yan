//! Impl methods and trait default bodies as call-graph nodes (#2739). Each body enters
//! `yan_callgraph::Graph` under the key a call resolves to: `Type.m` for a method of an impl
//! for `Type` (the interpreter's key for the same body), or the whole for-type,
//! `Keyed[Tag, V].m`, where impls whose for-types share a head define the same method (#2793
//! item 4); `Trait.m` for a trait's default body, which a call on a type whose impl takes the
//! default reaches (#2793 item 1). A call the elaborator resolved (`W.work(..)`), or whose
//! receiver has a module type with that method, is a `Call` edge to one key. A call through a
//! bound or a `dyn` value has no static target: it is a `Dyn` edge to every body of that method
//! the module has (class hierarchy analysis), which E714 and E318 follow and E602 does not
//! (decision #2747).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::{Cx, Edge, base, type_text, value_text};
use yan_core::ast::{Arg, Atom, Call, FnDef, Impl, Item, ItemKind, Kind, Param, TArg, TParam};
use yan_core::ast::{Name, Trait, Type};
use yan_core::subst;

/// The module's method bodies by key, and which bodies a method name can reach.
#[derive(Default)]
pub(crate) struct Methods<'m> {
    /// Each body by its graph key, in key order.
    pub defs: BTreeMap<String, &'m FnDef>,
    /// The impl that holds each impl body, by the body's key: one body, one key (#2793 item 4).
    impls: HashMap<String, &'m Impl>,
    /// Every impl of the module, in item order, with the key of each body it defines by name.
    all: Vec<(&'m Impl, HashMap<String, String>)>,
    /// The trait of each trait default body, by the body's key, and the body's implicit type
    /// parameters: `Self`, which the receiver's type instantiates (R1343), then the trait's own
    /// (R1245), which the impl of the trait for that type instantiates (#2793 item 2).
    defaults: HashMap<String, (&'m Trait, Vec<TParam>)>,
    /// A method's name to its bodies: the trait it belongs to, if any, and the body's key.
    by_name: HashMap<String, Vec<(Option<String>, String)>>,
    /// The signature, with its clauses, that an impl body's trait states for it, by the body's key.
    stated: HashMap<String, &'m FnDef>,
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

/// The graph key of method `m` of the impl at `k` of `impls`, the module's impls in item order:
/// `Box.get` for an impl for `Box[T]`, the interpreter's key for the same body. Impls whose
/// for-types share a head (RFC 0114 D4) and define the same method key it by the whole for-type,
/// `Keyed[Tag, V].text`, so that each body has its own key and every pass that takes the key
/// sees it once (#2793 item 4, practice 12); impls with one for-type that define the same method
/// add the impl's index.
fn impl_key(impls: &[&Impl], k: usize, m: &str) -> String {
    let defines = |i: &&&Impl| i.fns.iter().any(|f| f.path.join(".") == m);
    let ty = &impls[k].for_ty;
    let shared = |same: &dyn Fn(&Type) -> bool| {
        (impls.iter().filter(defines))
            .filter(|i| same(&i.for_ty))
            .count()
            > 1
    };
    if !shared(&|t| head(t) == head(ty)) {
        format!("{}.{m}", head(ty))
    } else if !shared(&|t| type_text(t) == type_text(ty)) {
        format!("{}.{m}", type_text(ty))
    } else {
        format!("{}#{k}.{m}", type_text(ty))
    }
}

/// `Self` as a type parameter of a trait's default body (#2793 item 2).
fn this() -> TParam {
    TParam {
        comptime: false,
        name: "Self".to_owned(),
        kind: Kind::Type,
        bounds: Vec::new(),
    }
}

/// The type parameters a signature of `t` has besides its own: `Self`, then the trait's.
pub(crate) fn implicit(t: &Trait) -> Vec<TParam> {
    (std::iter::once(this()).chain(t.tparams.iter().cloned())).collect()
}

impl<'m> Methods<'m> {
    pub(crate) fn new(items: &'m [Item]) -> Self {
        let mut m = Methods::default();
        let impls: Vec<&Impl> = (items.iter())
            .filter_map(|it| match &it.kind {
                ItemKind::Impl(i) => Some(i),
                _ => None,
            })
            .collect();
        let sigs: HashMap<(&Vec<Name>, &Vec<Name>), &FnDef> = (items.iter())
            .filter_map(|it| match &it.kind {
                ItemKind::Trait(t) => Some(t),
                _ => None,
            })
            .flat_map(|t| t.sigs.iter().map(move |f| ((&t.path, &f.path), f)))
            .filter(|(_, f)| !f.contracts.is_empty())
            .collect();
        for (k, i) in impls.iter().enumerate() {
            let tr = i.trait_.path.join(".");
            let mut keys = HashMap::new();
            for f in &i.fns {
                let name = f.path.join(".");
                let key = impl_key(&impls, k, &name);
                m.impls.insert(key.clone(), i);
                if let Some(sig) = sigs.get(&(&i.trait_.path, &f.path)) {
                    m.stated.insert(key.clone(), sig);
                }
                keys.insert(name, key.clone());
                m.add((!tr.is_empty()).then(|| tr.clone()), key, f);
            }
            m.all.push((i, keys));
        }
        for it in items {
            if let ItemKind::Trait(t) = &it.kind {
                let tr = t.path.join(".");
                let implicit = implicit(t);
                for f in t.sigs.iter().filter(|f| f.body.is_some()) {
                    let key = format!("{tr}.{}", f.path.join("."));
                    m.defaults.insert(key.clone(), (t, implicit.clone()));
                    m.add(Some(tr.clone()), key, f);
                }
            }
        }
        m
    }

    /// The key of the body of method `name` that impl `i` of the module defines.
    pub(crate) fn impl_body(&self, i: &Impl, name: &str) -> Option<&str> {
        (self.all.iter())
            .find(|(j, _)| std::ptr::eq(*j, i))
            .and_then(|(_, keys)| keys.get(name))
            .map(String::as_str)
    }

    /// Whether an impl of the module for `ty` has method `m` (#2770 item 3).
    pub(crate) fn has(&self, ty: &Type, m: &str) -> bool {
        (self.all.iter()).any(|(i, keys)| head(&i.for_ty) == head(ty) && keys.contains_key(m))
    }

    fn add(&mut self, tr: Option<String>, key: String, f: &'m FnDef) {
        let name = f.path.join(".");
        self.by_name
            .entry(name)
            .or_default()
            .push((tr, key.clone()));
        self.defs.insert(key, f);
    }

    /// The bodies of method `m` for a receiver whose type has head `ty`, of trait `tr` when the
    /// call names one. An impl for the type that defines `m` holds its body; of impls whose
    /// for-types share the head (RFC 0114 D4), those whose for-type the receiver's type,
    /// `receiver`, is an instance of, when it is one of any. With none, the type's impl of a
    /// trait that has a default body of `m` takes it: `Trait.m` (#2793 item 1).
    fn for_type(
        &self,
        ty: &str,
        m: &str,
        receiver: Option<&Type>,
        tr: Option<&str>,
    ) -> Vec<String> {
        let impls = (self.all.iter())
            .filter(|(i, _)| head(&i.for_ty) == ty)
            .filter(|(i, _)| tr.is_none_or(|t| i.trait_.path.join(".") == t));
        let defining: Vec<(&Impl, &String)> = (impls.clone())
            .filter_map(|(i, keys)| Some((*i, keys.get(m)?)))
            .collect();
        if !defining.is_empty() {
            let of = |i: &Impl| receiver.is_some_and(|r| instance(i, r));
            let mut keys: Vec<String> = (defining.iter())
                .filter(|(i, _)| of(i))
                .map(|(_, k)| (*k).clone())
                .collect();
            if keys.is_empty() {
                keys = defining.iter().map(|(_, k)| (*k).clone()).collect();
            }
            return keys;
        }
        let keys: BTreeSet<String> = impls
            .map(|(i, _)| format!("{}.{m}", i.trait_.path.join(".")))
            .filter(|k| self.defaults.contains_key(k))
            .collect();
        keys.into_iter().collect()
    }

    /// The bodies a call of `name` reaches, and how; `receiver` is the type of its receiver
    /// (R1343: its first value argument) when known. `module` is stripped from a qualified name.
    /// A call on a type whose impl of the trait takes the trait's default body reaches that
    /// body, `Trait.m`, by one `Call` edge, so that E714, E318, E602 and the facts of 6.4 see
    /// the same target (decision #2747 D2, #2793 item 1).
    pub(crate) fn targets(
        &self,
        module: &str,
        name: &str,
        receiver: Option<&Type>,
    ) -> Vec<(String, Edge)> {
        let (_, qual, m) = split(module, name);
        let Some(bodies) = self.by_name.get(m) else {
            return Vec::new();
        };
        let is_trait = |q: &str| bodies.iter().any(|(t, _)| t.as_deref() == Some(q));
        let edges = |keys: Vec<String>| match keys.as_slice() {
            [key] => vec![(key.clone(), Edge::Call)],
            _ => keys.into_iter().map(|k| (k, Edge::Dyn)).collect(),
        };
        match qual {
            // `W.work`: the elaborator resolved the call to the impl for `W`.
            Some(q) if !is_trait(q) => return edges(self.for_type(q, m, receiver, None)),
            _ => {}
        }
        // `work(let x)` or `Work.work(let x)`: dispatched on the receiver.
        if let Some(b) = receiver.and_then(base) {
            let keys = self.for_type(b, m, receiver, qual);
            if !keys.is_empty() {
                return edges(keys);
            }
        }
        let of_trait = |t: &Option<String>| qual.is_none() || t.as_deref() == qual;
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
    /// A dispatched call of a method of a trait the module declares is checked against the
    /// trait's signature, `Trait.m` by name, which carries the `cap` parameters of its `uses` as
    /// every body of it does (R1216, #2759), so a call through a bound checks with no impl in the
    /// module; its result and failure are that signature's, whose `Self` is the type of the
    /// receiver, unknown only for a `dyn` value (#2770 item 1). The trait is the one the call
    /// names, or else the one all its bodies belong to. The module declares its own traits, a
    /// sibling module's it names (the package linker copies them in, R1225) and a std trait's it
    /// names (the elaborator writes them in, marked `@std`, #2770 item 4). A trait it does not
    /// declare, which only hand-written Yan Core names, has no signature here: the call's
    /// arguments are checked against one of its bodies (an impl's before the trait's default)
    /// and its result is not typed; a dispatched call whose bodies belong to no trait, or to
    /// several, has no one signature unless it has one body.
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
            // A trait's default body is typed by its own signature, its `Self` the receiver's
            // type (#2793 item 1).
            let typed = match self.defaults.get(key) {
                Some((t, _)) => Some(of_trait(t, body, receiver)),
                None => self.of_impl(key, body, receiver),
            };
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
            let typed = of_trait(t, f, receiver);
            return Some(Sig::new(format!("{tr}.{m}"), f, Some(typed)));
        }
        let (first, _) = targets.first()?;
        let (name, tr) = match trs.into_iter().collect::<Vec<_>>()[..] {
            [Some(tr)] => (format!("{tr}.{m}"), Some(tr)),
            [None] if keys.len() == 1 => (first.clone(), None),
            _ => return None,
        };
        let key = keys.into_iter().find(|k| **k != name).unwrap_or(first);
        let body = *self.defs.get(key)?;
        // A trait the module does not declare: no signature here to type the call by.
        let typed = tr
            .is_none()
            .then(|| self.of_impl(key, body, receiver))
            .flatten();
        Some(Sig::new(name, body, typed))
    }

    /// The traits of the bodies `targets` that a value of type `receiver` may run, each once.
    fn givers(&self, targets: &[(String, Edge)], receiver: Option<&Type>) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        for (key, _) in targets {
            let tr = match (self.impl_of(key), receiver) {
                (Some(i), Some(r)) if instance(i, r) => i.trait_.path.join("."),
                _ => continue,
            };
            if !tr.is_empty() && !out.contains(&tr) {
                out.push(tr);
            }
        }
        out
    }

    /// The impl that holds body `key`, if it is an impl's.
    pub(crate) fn impl_of(&self, key: &str) -> Option<&'m Impl> {
        self.impls.get(key).copied()
    }

    /// The signature, with its clauses, that the trait of impl body `key` states for it.
    pub(crate) fn stated(&self, key: &str) -> Option<&'m FnDef> {
        self.stated.get(key).copied()
    }

    /// The trait whose default body `key` is (R1358), if it is one.
    pub(crate) fn default_of(&self, key: &str) -> Option<&'m Trait> {
        self.defaults.get(key).map(|(t, _)| *t)
    }

    /// The type parameters of body `key` beside its own: those of the impl that holds it (RFC
    /// 0114), or the implicit ones of a trait's default body, `Self` and the trait's own (#2793
    /// item 2).
    pub(crate) fn outer(&self, key: &str) -> &[TParam] {
        match (self.impl_of(key), self.defaults.get(key)) {
            (Some(i), _) => &i.tparams,
            (None, Some((_, ps))) => ps,
            (None, None) => &[],
        }
    }

    /// The type arguments a call of body `key` instantiates it at (#2758): the call's own, one
    /// for each of the method's type parameters, then one for each of its impl's (RFC 0114), or
    /// for a trait's default body one for `Self` and one for each of the trait's (#2793 item 2).
    /// The type of the call's receiver (R1343) gives the impl's, as every one of them appears in
    /// the for-type (R1228), and a default body's `Self`, whose impl of the trait gives the
    /// trait's parameters (R1245); the types of its other arguments give those the receiver's
    /// type does not, when it is not known (#2775 item 4). `args` holds the type of each value
    /// argument that is known, in order. A parameter no argument's type fixes is `None`: a fact
    /// about it cannot be decided at the call (`inst`). None when the call gives the method's
    /// own parameters no arguments, or when it instantiates no parameter at all.
    pub(crate) fn call_targs(
        &self,
        key: &str,
        targs: &[TArg],
        args: &[Option<&Type>],
    ) -> Option<Vec<Option<TArg>>> {
        let f = self.defs.get(key)?;
        if targs.len() != f.tparams.len() {
            return None;
        }
        let mut all: Vec<Option<TArg>> = targs.iter().cloned().map(Some).collect();
        let receiver = args.first().copied().flatten();
        let outer = self.outer(key);
        let mut env = self
            .impl_of(key)
            .map_or_else(subst::Env::new, |i| impl_env(i, receiver));
        let own = subst::env(&f.tparams, targs);
        let params = f.params.iter().filter_map(|p| match p {
            Param::Value { ty, .. } => Some(ty),
            Param::Cap { .. } => None,
        });
        for (p, a) in params.zip(args) {
            let Some(a) = a else { continue };
            let mut p = p.clone();
            subst::ty(&mut p, &own, &mut |_| {});
            let mut tried = env.clone();
            if subst::matches(&p, a, outer, &mut tried) {
                env = tried;
            }
        }
        if let (Some((t, _)), Some(TArg::Type(this))) = (self.defaults.get(key), env.get("Self")) {
            let this = this.clone();
            env.extend(self.trait_env(t, &this));
        }
        all.extend(outer.iter().map(|p| env.get(&p.name).cloned()));
        (!all.is_empty()).then_some(all)
    }

    /// The arguments the impl of trait `t` for type `ty` gives the trait's parameters (R1245):
    /// none when the module has no such impl.
    fn trait_env(&self, t: &Trait, ty: &Type) -> subst::Env {
        let tr = t.path.join(".");
        let Some((i, _)) =
            (self.all.iter()).find(|(i, _)| i.trait_.path.join(".") == tr && instance(i, ty))
        else {
            return subst::Env::new();
        };
        let at = impl_env(i, Some(ty));
        (t.tparams.iter().zip(&i.trait_.args))
            .map(|(p, a)| {
                let mut a = a.clone();
                if let TArg::Type(a) = &mut a {
                    subst::ty(a, &at, &mut |_| {});
                }
                (p.name.clone(), a)
            })
            .collect()
    }

    /// The one body a call of `name` on a receiver of type `receiver` reaches, when the type
    /// says which (`targets`): how a call through a bound resolves once the bound's parameter is
    /// instantiated (#2775 item 1).
    pub(crate) fn resolve(&self, module: &str, name: &str, receiver: &Type) -> Option<String> {
        match self.targets(module, name, Some(receiver)).as_slice() {
            [(key, Edge::Call)] => Some(key.clone()),
            _ => None,
        }
    }

    /// The names of the methods of trait `tr` with a body in the module: the functions a `dyn`
    /// value of the trait calls through its vtable (R1004).
    pub(crate) fn of_trait_named(&self, tr: &str) -> BTreeSet<&str> {
        (self.by_name.iter())
            .filter(|(_, bodies)| bodies.iter().any(|(t, _)| t.as_deref() == Some(tr)))
            .map(|(m, _)| m.as_str())
            .collect()
    }

    /// The signature of impl body `key` with R1216's substitutions, generic in the impl's type
    /// parameters the receiver's type does not fix.
    fn of_impl(&self, key: &str, f: &FnDef, receiver: Option<&Type>) -> Option<FnDef> {
        let i = self.impl_of(key)?;
        let mut env = impl_env(i, receiver);
        for (n, mut t) in self.self_env(key) {
            if let TArg::Type(t) = &mut t {
                subst::ty(t, &env, &mut |_| {});
            }
            env.insert(n, t);
        }
        let open = i.tparams.iter().filter(|p| !env.contains_key(&p.name));
        Some(generic(f, &env, open.cloned()))
    }

    /// What `Self` stands for in impl body `key` (R1216): the for-type, and the impl's
    /// associated types for `Self.A`, over the impl's type parameters. Empty for any other body.
    pub(crate) fn self_env(&self, key: &str) -> subst::Env {
        match self.impl_of(key) {
            Some(i) => assoc_env(i).0,
            None => subst::Env::new(),
        }
    }
}

/// What `Self` stands for in impl `i` (R1216): the for-type, and its associated types for
/// `Self.A`. An associated type may name another, declared before or after it: each is resolved
/// after the ones it names, so `type A = Self.B` with `type B = i64` gives `i64` in either order.
/// A cycle is left unresolved where it closes. So is an associated type whose resolution grows
/// past the instantiation bound (R772): it is the second value returned, E017 at the impl.
pub(crate) fn assoc_env(i: &Impl) -> (subst::Env, Option<&Name>) {
    let mut env = subst::Env::new();
    env.insert("Self".to_owned(), TArg::Type(i.for_ty.clone()));
    let decl: HashMap<String, &Type> = (i.assoc.iter())
        .map(|(a, t)| (format!("Self.{a}"), t))
        .collect();
    let mut active = Vec::new();
    let mut over = None;
    for (a, _) in &i.assoc {
        resolve_assoc(
            &format!("Self.{a}"),
            &decl,
            &mut env,
            &mut active,
            &mut over,
        );
    }
    let over = over.and_then(|k| i.assoc.iter().find(|(a, _)| k == format!("Self.{a}")));
    (env, over.map(|(a, _)| a))
}

/// Puts associated type `key` of `decl` into `env`, after the associated types its declaration
/// names. `active` holds the ones being resolved: a name on it closes a cycle and stays as written.
/// One whose resolution would not fit the instantiation bound stays as written, and the first
/// such is `over`: its size is measured before anything is cloned.
fn resolve_assoc(
    key: &str,
    decl: &HashMap<String, &Type>,
    env: &mut subst::Env,
    active: &mut Vec<String>,
    over: &mut Option<String>,
) {
    if env.contains_key(key) || active.iter().any(|k| k == key) {
        return;
    }
    let Some(&t) = decl.get(key) else { return };
    active.push(key.to_owned());
    let mut named = Vec::new();
    assoc_names(t, &mut named);
    for n in named.into_iter().filter(|n| decl.contains_key(n)) {
        resolve_assoc(&n, decl, env, active, over);
    }
    active.pop();
    if !crate::inst::fits_bound(t, env) {
        over.get_or_insert_with(|| key.to_owned());
        return;
    }
    let mut t = t.clone();
    subst::ty(&mut t, env, &mut |_| {});
    env.insert(key.to_owned(), TArg::Type(t));
}

/// The paths of several names that `t` mentions without arguments, such as `Self.A`.
fn assoc_names(t: &Type, out: &mut Vec<String>) {
    match t {
        Type::Named(n) if n.args.is_empty() && n.path.len() > 1 => out.push(n.path.join(".")),
        Type::Named(n) | Type::Dyn(n) => {
            for a in &n.args {
                if let TArg::Type(t) = a {
                    assoc_names(t, out);
                }
            }
        }
        Type::Tuple(ts) | Type::Union(ts) => ts.iter().for_each(|t| assoc_names(t, out)),
        Type::Fn(f) => {
            f.params.iter().for_each(|(_, t)| assoc_names(t, out));
            assoc_names(&f.ret, out);
            if let Some(t) = &f.fail {
                assoc_names(t, out);
            }
        }
        Type::Refined { ty, .. } => assoc_names(ty, out),
    }
}

/// The arguments the type of a call's receiver (R1343), `receiver`, gives the type parameters of
/// impl `i` (RFC 0114): none unless it is an instance of the impl's for-type.
fn impl_env(i: &Impl, receiver: Option<&Type>) -> subst::Env {
    let mut env = subst::Env::new();
    if let Some(r) = receiver
        && !subst::matches(&i.for_ty, r, &i.tparams, &mut env)
    {
        env.clear();
    }
    env
}

/// Whether type `ty` is an instance of impl `i`'s for-type (RFC 0114).
fn instance(i: &Impl, ty: &Type) -> bool {
    subst::matches(&i.for_ty, ty, &i.tparams, &mut subst::Env::new())
}

/// The head of type `t`: the last segment of its path, or its text.
fn head(t: &Type) -> String {
    base(t).map_or_else(|| type_text(t), str::to_owned)
}

/// The signature of trait `t`'s method `f` for a call whose receiver (R1343) has type
/// `receiver`, generic in the trait's own parameters: a dispatched call does not know which body
/// runs. The call dispatches on its receiver's type, so `Self` is that type where the receiver's
/// parameter names `Self`, as `Dup.dup(let x)` with `x: T` is a `T` (#2770 item 1); it stays
/// unknown for a `dyn` value, whose type is not the type of the body that runs, and for an
/// associated type `Self.A`, which the call does not say.
fn of_trait(t: &Trait, f: &FnDef, receiver: Option<&Type>) -> FnDef {
    let this = this();
    let mut env = subst::Env::new();
    let param = yan_core::trait_call::receiver_param_at(&f.params).map(|i| &f.params[i]);
    if let (Some(Param::Value { ty, .. }), Some(r)) = (param, receiver)
        && !matches!(r, Type::Dyn(_))
        && !subst::matches(ty, r, std::slice::from_ref(&this), &mut env)
    {
        env.clear();
    }
    let open = std::iter::once(this).chain(t.tparams.iter().cloned());
    generic(f, &env, open)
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
    pub(crate) fn receiver(&self, c: &Call) -> Option<&Type> {
        match yan_core::trait_call::receiver(&c.args) {
            Some(Arg::Value(_, Atom::Name(n, _), _)) => self.env.get(n).and_then(|b| b.ty.as_ref()),
            _ => None,
        }
    }

    /// Whether `c` calls a trait's function on a `dyn` value (R1343): `Get.get(let x)`, or a
    /// bare `get(let x)` that names no function of the module, with `x: dyn Get`. Which body
    /// runs is chosen by the value at run time, so `become` may not make the call (R260, E273,
    /// #2770 item 2).
    pub(crate) fn dyn_call(&self, c: &Call) -> bool {
        let through = match c.path.as_slice() {
            [m] => self.g.function(m).is_none() && yan_core::intrinsics::lookup(m).is_none(),
            [tr @ .., _] => {
                let tr = tr.join(".");
                self.g.traits.contains_key(&tr) || yan_core::trait_call::std_trait(&tr)
            }
            [] => false,
        };
        through && matches!(self.receiver(c), Some(Type::Dyn(_)))
    }

    /// The method bodies `c` reaches (#2739).
    pub(crate) fn method_targets(&self, c: &Call) -> Vec<(String, Edge)> {
        self.g
            .methods
            .targets(&self.g.module, &c.path.join("."), self.receiver(c))
    }

    /// Records the edges of a call of a method body, and its task roots in a `par` branch.
    /// Gives the bodies it reaches, none when it names no method of the module (E200, #2770 item
    /// 3), and how it is checked: its arguments (#2748), its result and failure (#2757).
    pub(crate) fn method_call(&mut self, c: &Call) -> (Vec<(String, Edge)>, Option<Sig<'m>>) {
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
            if self.g.gens.contains(key) {
                self.made_of(key);
            }
        }
        // A call resolved to one body instantiates its type parameters, as a call of a function
        // does (#2758); a dispatched call does not say which body runs until the type of its
        // receiver is known, at the body's instantiation (#2775 item 1).
        if let [(key, Edge::Call)] = targets.as_slice() {
            self.instantiates(key, c);
        } else {
            self.dispatches(c);
        }
        let (name, receiver) = (c.path.join("."), self.receiver(c));
        // Two traits give the receiver's type this method, and the call names neither (R1342).
        if let [a, b, ..] = self.g.methods.givers(&targets, receiver).as_slice() {
            let t = receiver.map(type_text).unwrap_or_default();
            let m = c.path.last().map(String::as_str).unwrap_or_default();
            let msg = yan_diag::message(
                "E250.method_core",
                &[("t", &t), ("m", m), ("a", a), ("b", b)],
            );
            self.err("E250", c.span, msg);
            return (targets, None);
        }
        let module = &self.g.module;
        let sig = (self.g.methods).signature(module, &name, &targets, receiver, &self.g.traits);
        (targets, sig)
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
        // `bound`: a call through a bound dispatches on its receiver, so `Self` is `T` there
        // (R1343, #2770 item 1), while `Self.Out` is not known. `dynamic`: a `dyn` value's
        // `Self` is not known, so only `Dup.n`'s result is.
        assert_eq!(codes(&src, false, "E201"), [51, 52, 53, 62, 64, 68]);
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

    /// #2770 item 1: a call through a bound on `T` gives `Self` the receiver's type, `T`, in
    /// its result; a `dyn` receiver leaves it unknown.
    #[test]
    fn a_call_through_a_bound_has_its_receivers_type_for_self() {
        let src = format!(
            "{TYPED}fn bound[T: Type is Dup](let x: T, let w: W) -> T {{
    let a: T = Dup.dup(let x)
    let b: W = Dup.dup(let x)
    let c: T = dup(let x)
    ret a
}}
fn dynamic(let x: dyn Dup) -> Unit {{
    let a: Str = Dup.dup(let x)
    ret ()
}}
"
        );
        assert_eq!(codes(&src, false, "E201"), [45]);
    }

    /// #2770 item 2: `become` of a call on a `dyn` value is E273 (R260), whether it names the
    /// trait or is a bare name; through a bound on a type parameter it is a direct call once
    /// monomorphised.
    #[test]
    fn become_of_a_call_on_a_dyn_value_is_e273() {
        let src = format!(
            "{TYPED}fn named(let x: dyn Dup) -> i64 {{
    become Dup.n(let x)
}}
fn bare(let x: dyn Dup) -> i64 {{
    become n(let x)
}}
fn bound[T: Type is Dup](let x: T) -> i64 {{
    become Dup.n(let x)
}}
fn n2(let x: dyn Dup) -> i64 {{
    ret 2
}}
fn direct(let x: dyn Dup) -> i64 {{
    become n2(let x)
}}
"
        );
        assert_eq!(codes(&src, false, "E273"), [44, 47]);
    }

    /// #2770 item 3: `Box.get(let b)` names the body of the generic impl for `Box[T]`, which
    /// `Methods` keys `Box.get`: it is no E200, and it is typed by that body. A method no impl
    /// has is still E200.
    #[test]
    fn a_method_of_a_generic_impl_is_named_by_its_type() {
        let src = format!(
            "{TYPED}fn f(let b: Box[i64]) -> Unit {{
    let a: i64 = Box.get(let b)
    let c: Str = Box.get(let b)
    let d: i64 = Box.put(let b)
    ret ()
}}
"
        );
        assert_eq!(codes(&src, false, "E200"), [46]);
        assert_eq!(codes(&src, false, "E201"), [45]);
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

    /// A call on a type whose impl takes the trait's default body is a call of that body
    /// (#2793 item 1), so a cycle through it needs `decreases` as one through an impl body does.
    #[test]
    fn recursion_through_a_default_body_needs_decreases() {
        let src = "record W { n: i64 }
trait Step {
    fn step(let self: Self, let k: i64) -> i64 {
        let r: i64 = f(let k)
        ret r
    }
}
impl Step for W {}
fn f(let k: i64) -> i64
    requires ge_i64(let k, let 0)
{
    let w: W = W { n: 1 }
    let r: i64 = Step.step(let w, let k)
    ret r
}
";
        assert_eq!(codes(src, false, "E602"), [4, 10]);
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

    /// A method's type parameters, its own and its impl's, carry what its body sends to its
    /// callers as a function's do (#2758): `W.put` at `Rc[i64]` by the call's type argument,
    /// `Box.put` at `Rc[i64]` by its receiver's type, and through `fwd`, which passes its own
    /// parameter on in the receiver's type. `Box[i64]` is Send; a dispatched call does not say
    /// which body runs.
    #[test]
    fn a_method_passes_on_what_it_sends() {
        let src = "record Cancelled {}
record W { n: i64 }
record Box[T: Type] { v: T }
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
trait Give {
    type Item
    fn give(let self: Self, inout tx: Sender[Self.Item], let v: Self.Item) -> Unit fail Cancelled
}
impl[T: Type] Give for Box[T] {
    type Item = T
    fn give(let self: Box[T], inout tx: Sender[T], let v: T) -> Unit fail Cancelled {
        let c: T = copy v
        std.chan.sender.send[T](inout tx, sink c)?
        ret ()
    }
}
fn fwd[U: Type](inout tx: Sender[U], let b: Box[U], let v: U) -> Unit fail Cancelled {
    give(let b, inout tx, let v)?
    ret ()
}
fn via[P: Type is Put](let p: P, inout tx: Sender[Rc[i64]], let r: Rc[i64]) -> Unit fail Cancelled {
    Put.put[Rc[i64]](let p, inout tx, let r)?
    ret ()
}
fn main(inout tx: Sender[Rc[i64]], inout ti: Sender[i64], let r: Rc[i64]) -> Unit fail Cancelled {
    let w: W = W { n: 1 }
    W.put[Rc[i64]](let w, inout tx, let r)?
    let b: Box[Rc[i64]] = Box[Rc[i64]] { v: r }
    give(let b, inout tx, let r)?
    fwd[Rc[i64]](inout tx, let b, let r)?
    let k: Box[i64] = Box[i64] { v: 1 }
    give(let k, inout ti, let 2)?
    ret ()
}
";
        assert_eq!(codes(src, false, "E415"), [37, 39, 40]);
    }

    /// A method's type parameters, its own and its impl's, carry a call of a std trait's
    /// function through their bound to its callers (R1246, #2758): E017 where the call
    /// instantiates one at a std handler type, by its type argument or its receiver's type.
    #[test]
    fn a_method_passes_on_a_call_through_a_std_bound() {
        // The module declares the std trait it calls through (R1351, #2782 item 4).
        let src = "@std
pub trait Sched {
    fn width(let self: Self) -> i64
}
record W { n: i64 }
record Box[T: Type] { h: T }
trait Wide {
    fn wide[S: Type is Sched](let self: Self, let x: S) -> i64
    fn width2(let self: Self) -> i64
}
impl Wide for W {
    fn wide[S: Type is Sched](let self: W, let x: S) -> i64 {
        let n: i64 = Sched.width(let x)
        ret n
    }
    fn width2(let self: W) -> i64 {
        ret 2
    }
}
impl[T: Type is Sched] Wide for Box[T] {
    fn wide[S: Type is Sched](let self: Box[T], let x: S) -> i64 {
        ret 1
    }
    fn width2(let self: Box[T]) -> i64 {
        let h: T = self.h
        let n: i64 = Sched.width(let h)
        ret n
    }
}
fn main() -> Unit {
    let w: W = W { n: 1 }
    let s: Sched = std.sched.pool()
    let a: i64 = W.wide[Sched](let w, let s)
    let b: Box[Sched] = Box[Sched] { h: s }
    let c: i64 = width2(let b)
    ret ()
}
";
        assert_eq!(codes(src, false, "E017"), [34, 36]);
    }

    #[test]
    fn a_call_through_a_bound_on_a_declared_std_trait_is_typed_and_stays_std() {
        // #2770 item 4: the elaborator declares a std trait the module names, marked `@std`.
        // A call through a bound on it is typed by that signature, and it is still a std
        // trait: at its handler type `Sched` the call is E017 (#2668).
        let src = "record FsError { path: Str }
record Other { code: i64 }
@std
pub trait Sched {
    fn width(let self: Self) -> i64
}
@std
pub trait Fs {
    fn read(let self: Self, let path: Str) -> Str fail FsError
}
fn wide[T: Type is Sched](let x: T) -> Str {
    let n: Str = Sched.width(let x)
    let m: i64 = Sched.width(let x, let 2)
    ret n
}
fn reads[T: Type is Fs](let f: T) -> Str fail Other {
    let s: Str = Fs.read(let f, let \"p\")?
    ret s
}
fn count[T: Type is Sched](let x: T) -> i64 {
    let n: i64 = Sched.width(let x)
    ret n
}
fn main() -> Unit {
    let h: Sched = std.sched.pool()
    let n: i64 = count[Sched](let h)
    ret ()
}
";
        assert_eq!(codes(src, false, "E201"), [13]);
        assert_eq!(codes(src, false, "E202"), [14]);
        assert_eq!(codes(src, false, "E310"), [18]);
        assert_eq!(codes(src, false, "E017"), [27]);
        assert!(codes(src, false, "E200").is_empty());
    }

    #[test]
    fn an_associated_type_resolves_through_another_in_either_order() {
        let src = "record W { n: i64 }
trait Get {
    type A
    type B
    fn get(let self: Self) -> Self.A
}
impl Get for W {
    type A = Self.B
    type B = i64
    fn get(let self: Self) -> Self.A {
        ret 1
    }
}
";
        assert!(codes(src, false, "E201").is_empty());
        let swapped = src.replace(
            "type A = Self.B\n    type B = i64",
            "type B = i64\n    type A = Self.B",
        );
        assert!(codes(&swapped, false, "E201").is_empty());
        // A cycle resolves to no number, and the check ends.
        let cycle = src.replace("type B = i64", "type B = Self.A");
        assert_eq!(codes(&cycle, false, "E201"), [12]);
    }

    /// Associated types that each name the next twice double at every step: resolving them is
    /// bounded and E017 at the impl, in either declaration order, even for a body that names
    /// none of them.
    #[test]
    fn an_associated_type_that_grows_past_the_bound_is_e017() {
        let n = 14;
        let decls = |order: &mut dyn Iterator<Item = usize>| -> String {
            order
                .map(|i| match i {
                    i if i == n => format!("    type A{i} = i64\n"),
                    i => format!("    type A{i} = Tuple(Self.A{j}, Self.A{j})\n", j = i + 1),
                })
                .collect()
        };
        let tys: String = (0..=n).map(|i| format!("    type A{i}\n")).collect();
        let src = |assoc: String| {
            format!(
                "record W {{ n: i64 }}\ntrait Get {{\n{tys}    fn get(let self: Self) -> i64\n}}\n\
                 impl Get for W {{\n{assoc}    fn get(let self: Self) -> i64 {{\n        ret 1\n    }}\n}}\n"
            )
        };
        let line = n as u32 + 7;
        let forward = src(decls(&mut (0..=n)));
        assert_eq!(codes(&forward, false, "E017"), [line]);
        let backward = src(decls(&mut (0..=n).rev()));
        assert_eq!(codes(&backward, false, "E017"), [line]);
        // Below the bound, nothing is reported.
        let small = forward.replace("Tuple(Self.A5, Self.A5)", "i64");
        assert!(codes(&small, false, "E017").is_empty());
    }
}
