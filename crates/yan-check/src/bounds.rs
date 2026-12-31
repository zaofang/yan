//! Bounds in Yan Core, the bounds step of the check order (22.3, #2140 item 11). Each bound of a
//! type parameter, each supertrait, each impl header and each `dyn` type that a signature, a field
//! or a `let` writes names a trait (10.1, R1210, E200): one the module declares, or a std trait
//! (`yan_core::derive::known_std`, the table the elaborator reads), at one type argument for each
//! of the trait's parameters (R1245, R1248, R1263, E343).
//! A trait that reaches itself through its supertraits is E297 (R1213). An impl of a trait of the
//! module requires an impl of each of its supertraits for the for-type (R1211, R1262, E296), and
//! a call or a written type that instantiates a bounded parameter needs a type argument that
//! meets the bound (R1212, R1230, R1246, E221): an impl whose bounds hold, or a type parameter
//! whose bounds reach the trait through supertraits.
//!
//! Only a trait the module declares is checked for being met. A std trait is not: a std derive
//! leaves no impl in Yan Core, so a bound on one is an obligation raise reads back (R1373), and
//! the auto traits have their own computation (R1040). An impl of a trait the module declares
//! is in the module (coherence, 10.2), unless the type is another module's, so only a type of the
//! module, a built-in or a type parameter is decided here; any other type is left to its module.

use std::collections::HashMap;

use yan_core::ast::{FnDef, Item, ItemKind, Named, Param, StmtKind, TArg, TParam, Trait, Type};
use yan_core::path::Node;
use yan_core::{subst, type_text};
use yan_diag::{Diagnostic, Span};

use super::inst::{GenericCall, tparams};
use super::{Globals, error, qualified};

/// How deep a generic impl's bounds are followed before a type is taken to meet a bound.
const DEPTH: usize = 16;

/// The bounds of each type parameter in scope, by its name.
type Scope = Vec<(String, Vec<Named>)>;

/// A value bound as the handler of a capability by `with` (7.3).
pub(crate) struct Handler {
    /// The binding body's key in the call graph.
    pub caller: String,
    pub item: String,
    /// The capability's trait.
    pub cap: Named,
    pub ty: Type,
    pub span: Span,
}

/// E200, E343, E297, E296 and E221 for `m`'s bounds; `calls` are the module's generic calls and
/// `handlers` the values it binds as handlers.
pub(crate) fn check(
    g: &Globals,
    file: &str,
    src: &str,
    calls: &[GenericCall],
    handlers: &[Handler],
    diags: &mut Vec<Diagnostic>,
) {
    let cx = Cx { g, file, src };
    for it in &g.ast.items {
        cx.names(it, diags);
        cx.written(it, diags);
        match &it.kind {
            ItemKind::Trait(t) if cx.own(&t.path.join(".")) => cx.cycle(it, t, diags),
            ItemKind::Impl(i) => cx.supers_held(it, i, diags),
            _ => {}
        }
    }
    for c in calls {
        cx.call(c, diags);
    }
    for h in handlers {
        cx.handler(h, diags);
    }
}

struct Cx<'a, 'm> {
    g: &'a Globals<'m>,
    file: &'a str,
    src: &'a str,
}

fn text(n: &Named) -> String {
    type_text(&Type::Named(n.clone()))
}

/// `t` as the bare type parameter it names, if it is one.
fn bare(t: &Type) -> Option<&str> {
    match t {
        Type::Named(n) if n.args.is_empty() && n.path.len() == 1 => Some(&n.path[0]),
        _ => None,
    }
}

fn scope_of<'p>(ps: impl Iterator<Item = &'p TParam>) -> Scope {
    ps.map(|p| (p.name.clone(), p.bounds.clone())).collect()
}

fn subst_named(n: &Named, env: &subst::Env) -> Named {
    let mut n = n.clone();
    subst::targs(&mut n.args, env, &mut |_| {});
    n
}

impl Cx<'_, '_> {
    fn err(&self, item: &str, code: &str, at: Span, msg: String, diags: &mut Vec<Diagnostic>) {
        let item = qualified(&self.g.module, item);
        diags.push(error(self.file, self.src, &item, code, at, msg));
    }

    /// A trait the module declares, not the declaration of a std trait (R1351).
    fn declared(&self, tr: &str) -> Option<&Trait> {
        (!self.g.std_traits.contains(tr))
            .then(|| self.g.traits.get(tr).copied())
            .flatten()
    }

    /// A trait the module itself declares: every impl of it is in the module, unless the type
    /// is another module's (coherence, 10.2). One of another module is copied in as `m.Tr`.
    fn own(&self, tr: &str) -> bool {
        !tr.contains('.') && self.declared(tr).is_some()
    }

    /// E200 or E343 for each bound, supertrait and impl header of `it` (10.1, R1210, R1245).
    fn names(&self, it: &Item, diags: &mut Vec<Diagnostic>) {
        let name = super::attrs::name(&it.kind);
        let fn_bounds = |f: &FnDef, diags: &mut Vec<Diagnostic>| {
            self.bounds(&f.tparams, &f.path.join("."), f.name_span, diags)
        };
        match &it.kind {
            ItemKind::Fn(f) | ItemKind::Gen(f) => fn_bounds(f, diags),
            ItemKind::Record(r) => self.bounds(&r.tparams, &name, it.span, diags),
            ItemKind::Sum(s) => self.bounds(&s.tparams, &name, it.span, diags),
            ItemKind::Newtype(n) => self.bounds(&n.tparams, &name, it.span, diags),
            ItemKind::Trait(t) => {
                for s in &t.supers {
                    self.names_trait(s, &name, it.span, diags);
                }
                for f in t.sigs.iter().chain(t.derived.iter().flatten()) {
                    fn_bounds(f, diags);
                }
            }
            ItemKind::Impl(i) => {
                let tr = i.trait_.path.join(".");
                self.names_trait(&i.trait_, &tr, it.span, diags);
                self.bounds(&i.tparams, &tr, it.span, diags);
                for f in &i.fns {
                    fn_bounds(f, diags);
                }
            }
            _ => {}
        }
    }

    fn bounds(&self, ps: &[TParam], item: &str, at: Span, diags: &mut Vec<Diagnostic>) {
        for b in ps.iter().flat_map(|p| &p.bounds) {
            self.names_trait(b, item, at, diags);
        }
    }

    /// `n` names a trait at as many type arguments as it takes: E200 or E343 otherwise.
    fn names_trait(&self, n: &Named, item: &str, at: Span, diags: &mut Vec<Diagnostic>) {
        let tr = n.path.join(".");
        let takes = match self.g.traits.get(&tr) {
            Some(t) => t.tparams.len(),
            None if yan_core::derive::DERIVABLE.contains(&tr.as_str()) => return,
            None if yan_core::derive::known_std(&tr) => yan_core::derive::std_params(&tr),
            None => {
                let msg = yan_diag::message("E200.unresolved_trait", &[("s", &tr)]);
                return self.err(item, "E200", at, msg, diags);
            }
        };
        if n.args.len() != takes {
            let msg = yan_diag::message(
                "E343",
                &[
                    ("tr", &tr),
                    ("given", &n.args.len().to_string()),
                    ("takes", &takes.to_string()),
                ],
            );
            self.err(item, "E343", at, msg, diags);
        }
    }

    /// The supertraits of `b` as type `t` holds it, each at its arguments: `Self` is `t` and
    /// the trait's parameters are `b`'s arguments (R1262).
    fn supers_at(&self, b: &Named, t: &Type) -> Vec<Named> {
        let tr = b.path.join(".");
        let Some(decl) = self.g.traits.get(&tr) else {
            let std = yan_core::derive::std_supers(&tr).iter();
            return std
                .map(|s| Named {
                    path: vec![(*s).to_owned()],
                    args: Vec::new(),
                })
                .collect();
        };
        let mut env = subst::env(&decl.tparams, &b.args);
        env.insert("Self".to_owned(), TArg::Type(t.clone()));
        decl.supers.iter().map(|s| subst_named(s, &env)).collect()
    }

    /// `b` and each trait it reaches through supertraits, at their arguments, `b` first.
    fn reaches(&self, b: &Named, t: &Type) -> Vec<Named> {
        let mut out = vec![b.clone()];
        let mut k = 0;
        // A cycle is E297; its arguments could grow, so the walk is bounded.
        while k < out.len() && out.len() < 64 {
            for s in self.supers_at(&out[k], t) {
                if !out.contains(&s) {
                    out.push(s);
                }
            }
            k += 1;
        }
        out
    }

    /// E297 at trait `t` for each of its supertraits that reaches `t` (R1213).
    fn cycle(&self, it: &Item, t: &Trait, diags: &mut Vec<Diagnostic>) {
        let name = t.path.join(".");
        for s in &t.supers {
            let s = s.path.join(".");
            if self.declared(&s).is_some() && self.implies(&s, &name) {
                let msg = yan_diag::message("E297", &[("name", &name), ("s", &s)]);
                self.err(&name, "E297", it.span, msg, diags);
            }
        }
    }

    /// A bound on trait `have` reaches trait `want` through supertraits, whatever the arguments.
    fn implies(&self, have: &str, want: &str) -> bool {
        let mut seen = vec![have.to_owned()];
        let mut k = 0;
        while k < seen.len() {
            if seen[k] == want {
                return true;
            }
            for s in self
                .g
                .traits
                .get(&seen[k])
                .into_iter()
                .flat_map(|t| &t.supers)
            {
                let s = s.path.join(".");
                if !seen.contains(&s) {
                    seen.push(s);
                }
            }
            k += 1;
        }
        false
    }

    /// E296 at impl `i` for each supertrait of its trait that its for-type does not implement
    /// (R1211, R1262).
    fn supers_held(&self, it: &Item, i: &yan_core::ast::Impl, diags: &mut Vec<Diagnostic>) {
        let tr = i.trait_.path.join(".");
        if self.declared(&tr).is_none() {
            return;
        }
        let scope = scope_of(i.tparams.iter());
        for s in self.supers_at(&i.trait_, &i.for_ty) {
            if self.unmet(&i.for_ty, &s, &scope, 0).is_some() {
                let msg = yan_diag::message(
                    "E296",
                    &[
                        ("for_ty", &type_text(&i.for_ty)),
                        ("tr", &text(&i.trait_)),
                        ("s", &text(&s)),
                    ],
                );
                self.err(&tr, "E296", it.span, msg, diags);
            }
        }
    }

    /// The type and the bound that keep `t` from meeting bound `want` under `scope`, when this
    /// module decides it; `None` when `t` meets it or another module does.
    fn unmet(&self, t: &Type, want: &Named, scope: &Scope, depth: usize) -> Option<(Type, Named)> {
        let tr = want.path.join(".");
        if self.declared(&tr).is_none() || depth > DEPTH {
            return None;
        }
        let fail = || Some((t.clone(), want.clone()));
        if let Some(p) = bare(t)
            && let Some((_, bs)) = scope.iter().find(|(n, _)| n == p)
        {
            let held = bs.iter().any(|b| self.reaches(b, t).contains(want));
            return (!held).then(fail).flatten();
        }
        match t {
            // `dyn Tr` implements its trait and every supertrait (RFC 0127 D2).
            Type::Dyn(n) => {
                let held = self.implies(&n.path.join("."), &tr);
                return (!held).then(fail).flatten();
            }
            Type::Named(n) if !self.decided(n) => return None,
            _ if !self.own(&tr) => return None,
            _ => {}
        }
        for i in self.impls_of(&tr) {
            let mut env = subst::Env::new();
            let args = (i.trait_.args.iter().zip(&want.args)).all(|(p, a)| match (p, a) {
                (TArg::Type(p), TArg::Type(a)) => subst::matches(p, a, &i.tparams, &mut env),
                (p, a) => p == a,
            });
            if !(args
                && i.trait_.args.len() == want.args.len()
                && subst::matches(&i.for_ty, t, &i.tparams, &mut env))
            {
                continue;
            }
            // The impl gives the trait where its bounds hold; one that does not is named at the
            // use (R1230).
            for p in &i.tparams {
                let Some(TArg::Type(a)) = env.get(&p.name) else {
                    continue;
                };
                for b in &p.bounds {
                    let b = subst_named(b, &env);
                    if let Some(u) = self.unmet(a, &b, scope, depth + 1) {
                        return Some(u);
                    }
                }
            }
            return None;
        }
        fail()
    }

    /// Whether the module decides what `n` implements: a type it declares, a built-in, or a
    /// type of std, all of one name. A type of another module, `m.P`, or an associated type,
    /// `Self.A`, is decided elsewhere, and so is a name it does not know.
    fn decided(&self, n: &Named) -> bool {
        let [name] = n.path.as_slice() else {
            return false;
        };
        let built_in = |n: &str| {
            yan_core::facts::scalar(n).is_some()
                || matches!(n, "Str" | "bool" | "char" | "Unit" | "BigInt")
        };
        // A built-in std type spelled by its full path beside a module's own type of its name,
        // `std.text.Str`, is the built-in (R1498, RFC 0234 D1).
        if let Some(b) = yan_core::std_copy::built_in(name) {
            return built_in(b);
        }
        !n.args.is_empty() || self.g.decls.contains_key(name) || built_in(name)
    }

    fn impls_of<'i>(&'i self, tr: &'i str) -> impl Iterator<Item = &'i yan_core::ast::Impl> + 'i {
        self.g
            .ast
            .items
            .iter()
            .filter_map(move |it| match &it.kind {
                ItemKind::Impl(i) if i.trait_.path.join(".") == tr => Some(i),
                _ => None,
            })
    }

    /// E221 at call `c` for each bound of its callee that its type arguments do not meet.
    fn call(&self, c: &GenericCall, diags: &mut Vec<Diagnostic>) {
        let Some((_, f, outer)) = self.g.body(&c.callee) else {
            return;
        };
        let ps: Vec<&TParam> = tparams(f, outer).collect();
        let env: subst::Env = (ps.iter().zip(&c.targs))
            .filter_map(|(p, a)| Some((p.name.clone(), a.clone()?)))
            .collect();
        let scope = self.body_scope(&c.caller);
        for (p, a) in ps.iter().zip(&c.targs) {
            let Some(TArg::Type(a)) = a else { continue };
            for b in &p.bounds {
                let b = subst_named(b, &env);
                if let Some((t, b)) = self.unmet(a, &b, &scope, 0) {
                    let msg = yan_diag::message("E221", &[("t", &type_text(&t)), ("b", &text(&b))]);
                    diags.push(error(self.file, self.src, &c.item, "E221", c.span, msg));
                }
            }
        }
    }

    /// E221 where the handler `h` does not implement its capability's trait (7.3).
    fn handler(&self, h: &Handler, diags: &mut Vec<Diagnostic>) {
        if let Some((t, b)) = self.unmet(&h.ty, &h.cap, &self.body_scope(&h.caller), 0) {
            let msg = yan_diag::message("E221", &[("t", &type_text(&t)), ("b", &text(&b))]);
            diags.push(error(self.file, self.src, &h.item, "E221", h.span, msg));
        }
    }

    /// The type parameters in scope in body `key`, with their bounds: its own and its impl's,
    /// or in a trait's default body, `Self` bounded by the trait (R1358).
    fn body_scope(&self, key: &str) -> Scope {
        let Some((_, f, outer)) = self.g.body(key) else {
            return Scope::new();
        };
        let mut scope = scope_of(tparams(f, outer));
        if let Some(t) = self.g.methods.default_of(key) {
            let this = Named {
                path: t.path.clone(),
                args: (t.tparams.iter())
                    .map(|p| TArg::Type(super::inst::param(&p.name)))
                    .collect(),
            };
            scope.retain(|(n, _)| n != "Self");
            scope.push(("Self".to_owned(), vec![this]));
        }
        scope
    }

    /// E221 for each type `it` writes, in a signature, a field or a `let`, that instantiates a
    /// bounded parameter of a record, sum or newtype at a type that does not meet the bound.
    fn written(&self, it: &Item, diags: &mut Vec<Diagnostic>) {
        let name = super::attrs::name(&it.kind);
        let own = |ps: &[TParam]| scope_of(ps.iter());
        match &it.kind {
            ItemKind::Fn(f) | ItemKind::Gen(f) => {
                self.fn_types(it, f, &own(&f.tparams), &subst::Env::new(), None, diags)
            }
            ItemKind::Impl(i) => {
                let scope = own(&i.tparams);
                self.ty(&i.for_ty, &scope, &name, it.span, diags);
                let this = HashMap::from([("Self".to_owned(), TArg::Type(i.for_ty.clone()))]);
                for (k, f) in i.fns.iter().enumerate() {
                    let mut s = scope.clone();
                    s.extend(own(&f.tparams));
                    self.fn_types(it, f, &s, &this, Some(k), diags);
                }
            }
            ItemKind::Record(r) => {
                for f in &r.fields {
                    self.ty(&f.ty, &own(&r.tparams), &name, it.span, diags);
                }
            }
            ItemKind::Sum(s) => {
                for f in s.variants.iter().flat_map(|v| v.fields.iter().flatten()) {
                    self.ty(&f.ty, &own(&s.tparams), &name, it.span, diags);
                }
            }
            ItemKind::Newtype(n) => self.ty(&n.ty, &own(&n.tparams), &name, it.span, diags),
            _ => {}
        }
    }

    /// The types of function `f` of item `it`, method `k` of an impl when `k` is given, with
    /// `this` put in for `Self`.
    fn fn_types(
        &self,
        it: &Item,
        f: &FnDef,
        scope: &Scope,
        this: &subst::Env,
        k: Option<usize>,
        diags: &mut Vec<Diagnostic>,
    ) {
        let name = f.path.join(".");
        let check = |t: &Type, at: Span, diags: &mut Vec<Diagnostic>| {
            let mut t = t.clone();
            subst::ty(&mut t, this, &mut |_| {});
            self.ty(&t, scope, &name, at, diags);
        };
        for p in &f.params {
            if let Param::Value { ty, .. } = p {
                check(ty, f.name_span, diags);
            }
        }
        check(&f.ret, f.name_span, diags);
        let mut lets = Vec::new();
        yan_core::path::walk(it, &mut |path, n| {
            let mine = match k {
                Some(k) => path.starts_with(&[3, k as u32]),
                None => true,
            };
            if let (true, Node::Stmt(s)) = (mine, n)
                && let StmtKind::Let { ty, .. } = &s.kind
            {
                lets.push((ty, s.span));
            }
        });
        for (t, at) in lets {
            check(t, at, diags);
        }
    }

    /// E221 for each instance in `t` of a record, sum or newtype of the module whose bound its
    /// argument does not meet.
    fn ty(&self, t: &Type, scope: &Scope, item: &str, at: Span, diags: &mut Vec<Diagnostic>) {
        match t {
            // `dyn Tr` names a trait as a bound does (10.1, #2140 item 9).
            Type::Dyn(n) => {
                self.names_trait(n, item, at, diags);
                for a in &n.args {
                    if let TArg::Type(a) = a {
                        self.ty(a, scope, item, at, diags);
                    }
                }
            }
            Type::Named(n) => {
                let head = n.path.join(".");
                if let Some(ps) = self.type_params(&head) {
                    let env = subst::env(ps, &n.args);
                    for (p, a) in ps.iter().zip(&n.args) {
                        let TArg::Type(a) = a else { continue };
                        for b in &p.bounds {
                            let b = subst_named(b, &env);
                            if let Some((u, b)) = self.unmet(a, &b, scope, 0) {
                                let msg = yan_diag::message(
                                    "E221.does_implement_which",
                                    &[("a", &type_text(&u)), ("tr", &text(&b)), ("ty", &head)],
                                );
                                self.err(item, "E221", at, msg, diags);
                            }
                        }
                    }
                }
                for a in &n.args {
                    if let TArg::Type(a) = a {
                        self.ty(a, scope, item, at, diags);
                    }
                }
            }
            Type::Tuple(ts) | Type::Union(ts) => {
                ts.iter().for_each(|t| self.ty(t, scope, item, at, diags))
            }
            Type::Fn(f) => {
                for (_, p) in &f.params {
                    self.ty(p, scope, item, at, diags);
                }
                self.ty(&f.ret, scope, item, at, diags);
                if let Some(e) = &f.fail {
                    self.ty(e, scope, item, at, diags);
                }
            }
            Type::Refined { ty, .. } => self.ty(ty, scope, item, at, diags),
        }
    }

    /// The type parameters of the record, sum or newtype the module declares as `head`.
    fn type_params(&self, head: &str) -> Option<&[TParam]> {
        self.g.ast.items.iter().find_map(|it| match &it.kind {
            ItemKind::Record(r) if r.path.join(".") == head => Some(&r.tparams[..]),
            ItemKind::Sum(s) if s.path.join(".") == head => Some(&s.tparams[..]),
            ItemKind::Newtype(n) if n.path.join(".") == head => Some(&n.tparams[..]),
            _ => None,
        })
    }
}
