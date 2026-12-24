//! Bounds on the type parameters of a generic record or sum (10.1): every instance a program
//! writes or constructs satisfies them, E221 otherwise. Generic code is checked once, so a type
//! parameter given as an argument must carry the bound itself.

use std::collections::HashSet;

use yan_diag::Span;
use yan_hir as j;

use crate::ty::Ty;
use crate::{Cx, Globals};

/// A trait at its type arguments, as a bound names it: `Ord`, `Into[str]` (10.1, RFC 0126).
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Bound {
    pub tr: String,
    pub args: Vec<Ty>,
}

impl Bound {
    pub(crate) fn plain(tr: impl Into<String>) -> Self {
        Self {
            tr: tr.into(),
            args: Vec::new(),
        }
    }

    pub(crate) fn subst(&self, map: &[(String, Ty)]) -> Self {
        Self {
            tr: self.tr.clone(),
            args: self.args.iter().map(|a| a.subst(map)).collect(),
        }
    }

    pub(crate) fn text(&self, yn: bool) -> String {
        if self.args.is_empty() {
            return self.tr.clone();
        }
        let args: Vec<String> = self
            .args
            .iter()
            .map(|a| if yn { a.yn() } else { a.to_string() })
            .collect();
        format!("{}[{}]", self.tr, args.join(", "))
    }

    pub(crate) fn core(&self) -> yan_core::ast::Named {
        yan_core::ast::Named {
            path: vec![self.tr.clone()],
            args: self
                .args
                .iter()
                .map(|a| yan_core::ast::TArg::Type(a.core()))
                .collect(),
        }
    }
}

/// The type parameters in scope with the bounds on each.
pub(crate) type Scope = [(String, Vec<Bound>)];

impl Globals {
    pub(crate) fn declare_tparams(
        &mut self,
        name: &str,
        ps: Vec<(String, Vec<Bound>)>,
        values: Option<Vec<bool>>,
    ) {
        if let Some(v) = values {
            self.value_params.insert(name.to_owned(), v);
        }
        let (names, bounds): (Vec<_>, Vec<_>) = ps.into_iter().unzip();
        if bounds.iter().any(|b: &Vec<Bound>| !b.is_empty()) {
            self.type_bounds.insert(name.to_owned(), bounds);
        }
        self.type_params.insert(name.to_owned(), names);
    }

    /// Brings the parameters of generic type `name` into scope.
    pub(crate) fn enter_tparams(&self, name: &str) {
        let ps = self.type_params.get(name).into_iter().flatten();
        let values = self.value_params.get(name);
        for (k, p) in ps.enumerate() {
            self.scope.borrow_mut().push(p.clone());
            if values.is_some_and(|v| v[k]) {
                self.vscope.borrow_mut().push(p.clone());
            }
        }
    }

    /// The parameters of generic type `name` as a scope.
    fn tparam_scope(&self, name: &str) -> Vec<(String, Vec<Bound>)> {
        let ps = self.type_params.get(name).into_iter().flatten();
        ps.enumerate()
            .map(|(k, p)| {
                let bs = self.type_bounds.get(name).map(|bs| bs[k].clone());
                (p.clone(), bs.unwrap_or_default())
            })
            .collect()
    }

    /// `t` meets bound `b`: an impl of the trait at the bound's arguments, or a type parameter
    /// of `scope` with a bound that satisfies it (RFC 0126 D2).
    pub(crate) fn holds(&self, t: &Ty, b: &Bound, scope: &Scope) -> bool {
        if b.args.is_empty() {
            return self.implements(t, &b.tr, scope);
        }
        match t {
            Ty::Err => true,
            Ty::Param(p) => scope
                .iter()
                .filter(|(n, _)| n == p)
                .flat_map(|(_, bs)| bs)
                .any(|x| self.with_supers(x, t).contains(b)),
            t => self.impls.get(&(b.tr.clone(), t.to_string())) == Some(&b.args),
        }
    }

    /// The arguments at which `t` implements the trait `tr`, when one impl or one bound of
    /// `scope` says so.
    pub(crate) fn bound_args(&self, t: &Ty, tr: &str, scope: &Scope) -> Option<Vec<Ty>> {
        match t {
            Ty::Param(p) => {
                let (_, bs) = scope.iter().find(|(n, _)| n == p)?;
                let mut at: Vec<Bound> = Vec::new();
                for b in bs.iter().flat_map(|b| self.with_supers(b, t)) {
                    if b.tr == tr && !at.contains(&b) {
                        at.push(b);
                    }
                }
                match at.as_slice() {
                    [b] => Some(b.args.clone()),
                    _ => None,
                }
            }
            t => self.impls.get(&(tr.to_owned(), t.to_string())).cloned(),
        }
    }

    /// `t` implements the trait `b`, one without parameters: an `impl`, or a type parameter of
    /// `scope` bounded by it.
    pub(crate) fn implements(&self, t: &Ty, b: &str, scope: &Scope) -> bool {
        // The std `TotalOrd` is the order sorting uses (RFC 0169 D3): every `Ord` type has it by
        // its `Ord` order, a float by `total_cmp` (D4), a tuple or list by its elements.
        if b == "TotalOrd" && !self.traits.contains_key("TotalOrd") {
            match t {
                t if t.is_float() => return true,
                Ty::Tuple(ts) => return ts.iter().all(|t| self.implements(t, b, scope)),
                Ty::List(e) | Ty::View(e) => return self.implements(e, b, scope),
                t if self.implements(t, "Ord", scope) => return true,
                _ => {}
            }
        }
        match t {
            Ty::Err => true,
            Ty::Param(p) => scope
                .iter()
                .any(|(n, bs)| n == p && bs.iter().any(|x| self.implies(&x.tr, b))),
            // `dyn Trait` implements its trait and every supertrait (RFC 0127 D2).
            Ty::Dyn(tr, _) => self.implies(tr, b),
            // The auto traits are one structural computation, the one E415 and E417 ask (6.4, R1040).
            t if matches!(b, "Send" | "Sync") => {
                let a = yan_core::auto_traits::auto_traits(&|n| self.decl(n), &t.core());
                if b == "Send" { a.send } else { a.sync }
            }
            // A std record has `Eq` and `Hash` by its fields, as `OsStr` does (R1347, #3018).
            Ty::Data(n) if matches!(b, "Eq" | "Hash") && self.std_records.contains(n) => self
                .records
                .get(n)
                .is_some_and(|fs| fs.iter().all(|f| self.implements(&f.ty, b, scope))),
            // A std capability's handler type is its trait's opaque type, `pool() -> Sched` (7.2).
            Ty::Data(n) if n == b && yan_std::registry::is_capability(n) => true,
            Ty::Int | Ty::Float | Ty::BigInt | Ty::Fixed(_) if b == "Num" => true,
            // Floats are `Eq` (IEEE `==`) but neither `Hash` (R344) nor `Ord` (RFC 0169 D2).
            Ty::Int | Ty::Float | Ty::BigInt | Ty::Fixed(_) | Ty::Str | Ty::Char | Ty::Bool
                if matches!(b, "Eq" | "Ord" | "Hash") =>
            {
                b == "Eq" || !t.is_float()
            }
            Ty::Tuple(ts) if matches!(b, "Eq" | "Ord" | "Hash") => {
                ts.iter().all(|t| self.implements(t, b, scope))
            }
            Ty::List(t) | Ty::View(t) if matches!(b, "Eq" | "Ord") => self.implements(t, b, scope),
            // A `StrView` compares by its chars, as a `str` does; a view is no key (4.5).
            Ty::StrView => matches!(b, "Eq" | "Ord"),
            Ty::Coll("bytes", _) => matches!(b, "Eq" | "Ord" | "Hash"),
            Ty::Coll("bytearray", _) => b == "Eq",
            Ty::Coll("Secret", ts) if b == "Eq" => self.implements(&ts[0], b, scope),
            Ty::Coll("Path" | "WindowsPath", _) if matches!(b, "Eq" | "Ord" | "Hash") => true,
            Ty::Str | Ty::Coll("Path", _) if b == "AsPath" => true,
            Ty::Coll("Duration" | "Instant", _) => matches!(b, "Eq" | "Ord" | "Hash"),
            Ty::Coll("MonoInstant", _) => matches!(b, "Eq" | "Ord"),
            // RFC 0175 D1: no `Num`, so no arithmetic.
            Ty::Coll("StrIndex", _) => matches!(b, "Eq" | "Ord" | "Hash"),
            Ty::Coll("PlainDate" | "PlainTime" | "PlainDateTime", _) => {
                matches!(b, "Eq" | "Ord" | "Hash")
            }
            Ty::Coll("Period" | "TimeZone", _) => matches!(b, "Eq" | "Hash"),
            t => {
                self.impls.contains_key(&(b.to_owned(), t.to_string()))
                    || matches!(t, Ty::Data(n) | Ty::Inst(n, _) if self.derived.contains(&(b.to_owned(), n.clone())))
                    || self.generic_implements(t, b, scope)
            }
        }
    }

    /// The first type parameter that `==` on a value of `t` compares without a bound reaching
    /// `Eq`: `t` itself, an element of a list, view, set, tuple, option, result or dict of it,
    /// or a field of a generic record or sum that derives `Eq`, at the instance's arguments
    /// (10.3: comparison resolves to `Eq`; R1212: a parameter calls the functions of the traits
    /// its bounds reach; R1183: a derived impl's field requirements hold per instance). Any
    /// other record or sum is left to its own impls (RFC 0208 D2).
    pub(crate) fn eq_unbounded_param(&self, t: &Ty, scope: &Scope) -> Option<String> {
        self.eq_unbounded(t, scope, &mut HashSet::new())
    }

    fn eq_unbounded(&self, t: &Ty, scope: &Scope, seen: &mut HashSet<String>) -> Option<String> {
        match t {
            Ty::Param(p) => (!self.implements(t, "Eq", scope)).then(|| p.clone()),
            Ty::List(e) | Ty::View(e) | Ty::Set(e) | Ty::Option(e) => {
                self.eq_unbounded(e, scope, seen)
            }
            Ty::Dict(k, v) | Ty::Result(k, v) => self
                .eq_unbounded(k, scope, seen)
                .or_else(|| self.eq_unbounded(v, scope, seen)),
            Ty::Tuple(ts) => ts.iter().find_map(|t| self.eq_unbounded(t, scope, seen)),
            // A derived `Eq` compares each field at the instance's arguments (RFC 0208 D3); an
            // instance already being walked, as through a recursive field, adds nothing.
            Ty::Inst(n, args)
                if self.derived.contains(&("Eq".to_owned(), n.clone()))
                    && seen.insert(t.to_string()) =>
            {
                let ps = self.type_params.get(n).into_iter().flatten().cloned();
                let map: Vec<(String, Ty)> = ps.zip(args.iter().cloned()).collect();
                let record = self.records.get(n).into_iter().flatten();
                let variants = self
                    .sums
                    .get(n)
                    .into_iter()
                    .flatten()
                    .flat_map(|(_, fs)| fs);
                record
                    .chain(variants)
                    .find_map(|f| self.eq_unbounded(&f.ty.subst(&map), scope, seen))
            }
            _ => None,
        }
    }

    /// Each `(argument, trait, type)` where an instance inside `t` gives generic `type` an
    /// argument that does not implement a bound of its parameter.
    pub(crate) fn unmet(&self, t: &Ty, scope: &Scope, out: &mut Vec<(Ty, Bound, String)>) {
        match t {
            Ty::Inst(n, args) => {
                if let Some(bounds) = self.type_bounds.get(n) {
                    for (a, bs) in args.iter().zip(bounds) {
                        for b in bs.iter().filter(|b| !self.holds(a, b, scope)) {
                            out.push((a.clone(), b.clone(), n.clone()));
                        }
                    }
                }
                args.iter().for_each(|a| self.unmet(a, scope, out));
            }
            Ty::List(t) | Ty::Set(t) | Ty::Option(t) | Ty::Array(_, t) => self.unmet(t, scope, out),
            Ty::Dict(k, v) | Ty::Result(k, v) => {
                self.unmet(k, scope, out);
                self.unmet(v, scope, out);
            }
            Ty::Coll(_, ts) | Ty::Tuple(ts) | Ty::Union(ts) | Ty::Foreign(_, ts) => {
                ts.iter().for_each(|t| self.unmet(t, scope, out))
            }
            Ty::Fn(_, ps, r, e) => {
                ps.iter().for_each(|t| self.unmet(t, scope, out));
                self.unmet(r, scope, out);
                if let Some(e) = e {
                    self.unmet(e, scope, out);
                }
            }
            _ => {}
        }
    }
}

/// E221 at `at` for each instance inside `t` that breaks a bound, and for each `dict` key or
/// `set` element type in it that holds a float (7.7, [`crate::float_keys`]).
pub(crate) fn check(g: &Globals, t: &Ty, scope: &Scope, at: Span, item: &str, cx: &mut Cx) {
    crate::float_keys::check(g, t, at, item, cx);
    if g.type_bounds.is_empty() {
        return;
    }
    let mut out = Vec::new();
    g.unmet(t, scope, &mut out);
    for (a, tr, ty) in out {
        let a = if cx.yn { a.yn() } else { a.to_string() };
        let tr = tr.text(cx.yn);
        cx.err(
            "E221",
            at,
            item,
            yan_diag::message(
                "E221.does_implement_which",
                &[("a", &a), ("tr", &tr), ("ty", &ty)],
            ),
        );
    }
}

/// E221 for each instance in the signature of `f` that breaks a bound.
pub(crate) fn signature(g: &Globals, s: &crate::Sig, f: &j::FuncDef, cx: &mut Cx) {
    for p in &s.params {
        check(g, &p.ty, &s.tparams, p.span, &f.name, cx);
    }
    for t in [Some(&s.ret), s.fail.as_ref()].into_iter().flatten() {
        check(g, t, &s.tparams, f.name_span, &f.name, cx);
    }
}

/// E221 for each field of `m` that names an instance against its bounds or keys a `dict` or
/// `set` by a float.
pub(crate) fn declared(g: &Globals, m: &j::Module, cx: &mut Cx) {
    for it in &m.items {
        match &it.kind {
            j::ItemKind::Record(c) => {
                let scope = g.tparam_scope(&c.name);
                for f in g.records.get(&c.name).into_iter().flatten() {
                    check(g, &f.ty, &scope, f.ty_span, &c.name, cx);
                }
            }
            j::ItemKind::Type(t) => {
                let scope = g.tparam_scope(&t.name);
                let vs = g.sums.get(&t.name).into_iter().flatten();
                for f in vs.flat_map(|(_, fs)| fs) {
                    check(g, &f.ty, &scope, f.ty_span, &t.name, cx);
                }
            }
            _ => {}
        }
    }
}
