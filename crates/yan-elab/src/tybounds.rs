//! Bounds on the type parameters of a generic record or sum (10.1): every instance a program
//! writes or constructs satisfies them, E221 otherwise. Generic code is checked once, so a type
//! parameter given as an argument must carry the bound itself.

use yan_diag::Span;
use yan_hir as j;

use crate::ty::Ty;
use crate::{Cx, Globals};

/// The type parameters in scope with the traits that bound each.
pub(crate) type Scope = [(String, Vec<String>)];

impl Globals {
    pub(crate) fn declare_tparams(
        &mut self,
        name: &str,
        ps: Vec<(String, Vec<String>)>,
        values: Option<Vec<bool>>,
    ) {
        if let Some(v) = values {
            self.value_params.insert(name.to_owned(), v);
        }
        let (names, bounds): (Vec<_>, Vec<_>) = ps.into_iter().unzip();
        if bounds.iter().any(|b: &Vec<String>| !b.is_empty()) {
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
    fn tparam_scope(&self, name: &str) -> Vec<(String, Vec<String>)> {
        let ps = self.type_params.get(name).into_iter().flatten();
        ps.enumerate()
            .map(|(k, p)| {
                let bs = self.type_bounds.get(name).map(|bs| bs[k].clone());
                (p.clone(), bs.unwrap_or_default())
            })
            .collect()
    }

    /// `t` implements trait `b`: an `impl`, or a type parameter of `scope` bounded by it.
    pub(crate) fn implements(&self, t: &Ty, b: &str, scope: &Scope) -> bool {
        match t {
            Ty::Err => true,
            Ty::Param(p) => scope
                .iter()
                .any(|(n, bs)| n == p && bs.iter().any(|x| self.implies(x, b))),
            // `dyn Trait` implements its trait and every supertrait (RFC 0126 D2).
            Ty::Dyn(tr, _) => self.implies(tr, b),
            Ty::Int | Ty::Float | Ty::BigInt | Ty::Fixed(_) if b == "Num" => true,
            Ty::Int | Ty::Float | Ty::BigInt | Ty::Fixed(_) | Ty::Str | Ty::Char | Ty::Bool
                if matches!(b, "Eq" | "Ord" | "Hash") =>
            {
                !(b == "Hash" && matches!(t, Ty::Float | Ty::Fixed("f32" | "f64")))
            }
            Ty::Tuple(ts) if matches!(b, "Eq" | "Ord" | "Hash") => {
                ts.iter().all(|t| self.implements(t, b, scope))
            }
            Ty::List(t) if matches!(b, "Eq" | "Ord") => self.implements(t, b, scope),
            Ty::Coll("bytes", _) => matches!(b, "Eq" | "Ord" | "Hash"),
            Ty::Coll("bytearray", _) => b == "Eq",
            Ty::Coll("Secret", ts) if b == "Eq" => self.implements(&ts[0], b, scope),
            Ty::Coll("Path" | "WindowsPath", _) if matches!(b, "Eq" | "Ord" | "Hash") => true,
            Ty::Str | Ty::Coll("Path", _) if b == "AsPath" => true,
            Ty::Coll("Duration" | "Instant", _) => matches!(b, "Eq" | "Ord" | "Hash"),
            Ty::Coll("MonoInstant", _) => matches!(b, "Eq" | "Ord"),
            Ty::Coll("PlainDate" | "PlainTime" | "PlainDateTime", _) => {
                matches!(b, "Eq" | "Ord" | "Hash")
            }
            Ty::Coll("Period" | "TimeZone", _) => matches!(b, "Eq" | "Hash"),
            t => {
                self.impls.contains(&(b.to_owned(), t.to_string()))
                    || matches!(t, Ty::Data(n) | Ty::Inst(n, _) if self.derived.contains(&(b.to_owned(), n.clone())))
                    || self.generic_implements(t, b, scope)
            }
        }
    }

    /// Each `(argument, trait, type)` where an instance inside `t` gives generic `type` an
    /// argument that does not implement a bound of its parameter.
    pub(crate) fn unmet(&self, t: &Ty, scope: &Scope, out: &mut Vec<(Ty, String, String)>) {
        match t {
            Ty::Inst(n, args) => {
                if let Some(bounds) = self.type_bounds.get(n) {
                    for (a, bs) in args.iter().zip(bounds) {
                        for b in bs.iter().filter(|b| !self.implements(a, b, scope)) {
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
            Ty::Fn(_, ps, r) => {
                ps.iter().for_each(|t| self.unmet(t, scope, out));
                self.unmet(r, scope, out);
            }
            _ => {}
        }
    }
}

/// E221 at `at` for each instance inside `t` that breaks a bound.
pub(crate) fn check(g: &Globals, t: &Ty, scope: &Scope, at: Span, item: &str, cx: &mut Cx) {
    if g.type_bounds.is_empty() {
        return;
    }
    let mut out = Vec::new();
    g.unmet(t, scope, &mut out);
    for (a, tr, ty) in out {
        let a = if cx.yn { a.yn() } else { a.to_string() };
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
    if g.type_bounds.is_empty() {
        return;
    }
    for p in &s.params {
        check(g, &p.ty, &s.tparams, p.span, &f.name, cx);
    }
    for t in [Some(&s.ret), s.fail.as_ref()].into_iter().flatten() {
        check(g, t, &s.tparams, f.name_span, &f.name, cx);
    }
}

/// E221 for each field of `m` that names an instance against its bounds.
pub(crate) fn declared(g: &Globals, m: &j::Module, cx: &mut Cx) {
    if g.type_bounds.is_empty() {
        return;
    }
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
