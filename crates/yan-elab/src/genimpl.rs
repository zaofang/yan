//! Impls with type parameters (10.2, RFC 0114): `impl[T: A] Tr for Pair[T]`. The for-type is a
//! pattern over the impl's parameters; a type implements the trait when the pattern matches it
//! and the bounds hold for the matched arguments. The methods are checked once, under the
//! bounds, and `yan-opt` instantiates the impl at each type a call reaches.

use std::collections::HashMap;

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;

use crate::tybounds::{Bound, Scope};
use crate::{Cx, Globals, R, Sig, Ty, impl_trait, lower, sig, tparams, tybounds, unsupported};

/// The code of an impl whose for-type its parameters cannot range over (RFC 0114 D2).
const FOR_TYPE: &str = "E299";

pub(crate) struct GenImpl {
    pub tr: String,
    /// The impl's parameters and the traits that bound each.
    pub tparams: Vec<(String, Vec<Bound>)>,
    pub for_ty: Ty,
    /// Each method's signature, the impl's parameters first among its type parameters.
    pub methods: HashMap<String, Sig>,
    pub at: Span,
}

/// The head of an impl as overlap sees it: trait, parameters, for-type and position, and the
/// module of an impl copied from another one ("" for the module's own), where a label at it goes.
pub(crate) struct Head {
    pub tr: String,
    pub params: Vec<String>,
    pub for_ty: Ty,
    pub at: Span,
    pub module: String,
}

/// Records the generic impl `i`, giving its head for the overlap check; `None` once refused.
pub(crate) fn collect(g: &mut Globals, i: &j::Impl, at: Span, cx: &mut Cx) -> R<Option<Head>> {
    let (Some(tr), true) = (impl_trait(i), i.args.is_empty()) else {
        return unsupported(yan_diag::message("genimpl.impl_type_parameters", &[]));
    };
    let outer = g.scope.borrow().len();
    let r = tparams(
        g,
        &i.tparams,
        &yan_diag::message("genimpl.value_parameter_impl", &[]),
        at,
        cx,
    )
    .and_then(|tps| head(g, i, &tr, tps, at, cx));
    g.scope.borrow_mut().truncate(outer);
    *g.self_ty.borrow_mut() = None;
    r
}

fn head(
    g: &mut Globals,
    i: &j::Impl,
    tr: &str,
    tps: Vec<(String, Vec<Bound>)>,
    at: Span,
    cx: &mut Cx,
) -> R<Option<Head>> {
    let for_ty = g.ty(&i.for_ty, cx, at)?;
    let refused = match &for_ty {
        Ty::Err => return Ok(None),
        Ty::Param(p) => Some(yan_diag::message(
            "genimpl.impl_bare_parameter",
            &[("p", &p.to_string())],
        )),
        Ty::Data(_) | Ty::Inst(..) => {
            tps.iter().find(|(n, _)| !for_ty.mentions(n)).map(|(n, _)| {
                yan_diag::message(
                    "genimpl.parameter_does_appear",
                    &[("n", &n.to_string()), ("for_ty", &for_ty.to_string())],
                )
            })
        }
        t => Some(yan_diag::message(
            "genimpl.record_sum_newtype",
            &[("t", &t.to_string())],
        )),
    };
    if let Some(msg) = refused {
        cx.err(FOR_TYPE, at, tr, msg);
        return Ok(None);
    }
    *g.self_ty.borrow_mut() = Some(for_ty.clone());
    let mut methods = HashMap::new();
    for (_, f) in &i.fns {
        let mut s = sig(g, f, cx)?;
        s.tparams.splice(0..0, tps.iter().cloned());
        methods.insert(f.name.clone(), s);
    }
    crate::method_attrs::declare(g, &for_ty.to_string(), &i.fns);
    let names = tps.iter().map(|(n, _)| n.clone()).collect();
    claim(g, i, tr, &tps, &for_ty);
    g.generic_impls.push(GenImpl {
        tr: tr.to_owned(),
        tparams: tps,
        for_ty: for_ty.clone(),
        methods,
        at,
    });
    Ok(Some(Head {
        tr: tr.to_owned(),
        params: names,
        for_ty,
        at,
        module: String::new(),
    }))
}

/// Records what `i` claims when it is an `unsafe impl` of Send or Sync for the type `for_ty` (6.4).
pub(crate) fn claim(
    g: &mut Globals,
    i: &j::Impl,
    tr: &str,
    tps: &[(String, Vec<Bound>)],
    for_ty: &Ty,
) {
    let y::Type::Named(n) = for_ty.core() else {
        return;
    };
    if !i.unsafe_ || !matches!(tr, "Send" | "Sync") {
        return;
    }
    let params = (tps.iter())
        .map(|(name, bs)| y::TParam {
            comptime: false,
            name: name.clone(),
            kind: y::Kind::Type,
            bounds: bs.iter().map(Bound::core).collect(),
        })
        .collect();
    let name = n.path.join(".");
    let claim = yan_core::facts::Claim {
        send: tr == "Send",
        params,
        for_ty: y::Type::Named(n),
    };
    g.claims.entry(name).or_default().push(claim);
}

/// Lowers the generic impl at `at`; `None` when `collect` refused it.
pub(crate) fn lower(g: &Globals, i: &j::Impl, at: Span, cx: &mut Cx) -> R<Option<y::ItemKind>> {
    let Some(gi) = g.generic_impls.iter().find(|x| x.at == at) else {
        return Ok(None);
    };
    let outer = g.scope.borrow().len();
    g.scope
        .borrow_mut()
        .extend(gi.tparams.iter().map(|(n, _)| n.clone()));
    *g.self_ty.borrow_mut() = Some(gi.for_ty.clone());
    let r = lower_body(g, gi, i, at, cx);
    *g.self_ty.borrow_mut() = None;
    g.scope.borrow_mut().truncate(outer);
    r.map(Some)
}

fn lower_body(g: &Globals, gi: &GenImpl, i: &j::Impl, at: Span, cx: &mut Cx) -> R<y::ItemKind> {
    let mut fns = Vec::new();
    for (_, f) in &i.fns {
        let s = &gi.methods[&f.name];
        let at = cx.diags.len();
        crate::self_param::mark(f, s, cx);
        tybounds::signature(g, s, f, cx);
        // The impl's parameters belong to the impl; a method keeps its own.
        let name = format!("{}.{}", yan_core::type_text(&gi.for_ty.core()), f.name);
        let mut def =
            crate::package::method_body(cx, i, f, name, |cx| lower::function(g, f, s, false, cx))?;
        cx.method_ranges.push(at..cx.diags.len());
        def.tparams.drain(..gi.tparams.len());
        fns.push(def);
    }
    let mut assoc = Vec::new();
    for (n, t) in &i.assoc {
        assoc.push((n.clone(), g.ty(t, cx, at)?.core()));
    }
    Ok(y::ItemKind::Impl(y::Impl {
        // A generic `unsafe impl` stays one in Yan Core, as any other impl does (R1288, #2759).
        is_unsafe: i.unsafe_,
        tparams: gi
            .tparams
            .iter()
            .map(|(n, bs)| y::TParam {
                comptime: false,
                name: n.clone(),
                kind: y::Kind::Type,
                bounds: bs.iter().map(Bound::core).collect(),
            })
            .collect(),
        trait_: y::Named {
            path: vec![gi.tr.clone()],
            args: Vec::new(),
        },
        for_ty: gi.for_ty.core(),
        assoc,
        fns,
    }))
}

/// The earlier impl of `tr` whose for-type unifies with `for_ty` (RFC 0114 D3). Bounds do not
/// make two impls disjoint.
pub(crate) fn overlap<'h>(
    heads: &'h [Head],
    tr: &str,
    params: &[String],
    for_ty: &Ty,
) -> Option<&'h Head> {
    let apart = |ps: &[String], t: &Ty, side: &str| {
        let map: Vec<_> = ps
            .iter()
            .map(|p| (p.clone(), Ty::Param(format!("{side}.{p}"))))
            .collect();
        t.subst(&map)
    };
    let new = apart(params, for_ty, "new");
    heads
        .iter()
        .filter(|h| h.tr == tr)
        .find(|h| unify(&apart(&h.params, &h.for_ty, "old"), &new, &mut Vec::new()))
}

/// Two-sided unification; every `Ty::Param` is a variable.
fn unify(a: &Ty, b: &Ty, sub: &mut Vec<(String, Ty)>) -> bool {
    let (a, b) = (resolve(a, sub), resolve(b, sub));
    match (&a, &b) {
        (Ty::Param(p), Ty::Param(q)) if p == q => true,
        (Ty::Param(p), t) | (t, Ty::Param(p)) => {
            let t = t.subst(sub);
            if t.mentions(p) {
                return false;
            }
            sub.push((p.clone(), t));
            true
        }
        _ => match (parts(&a), parts(&b)) {
            (Some((m, xs)), Some((n, ys))) => {
                m == n && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| unify(x, y, sub))
            }
            _ => a == b,
        },
    }
}

fn resolve(t: &Ty, sub: &[(String, Ty)]) -> Ty {
    match t {
        Ty::Param(p) => match sub.iter().find(|(n, _)| n == p) {
            Some((_, u)) => resolve(u, sub),
            None => t.clone(),
        },
        _ => t.clone(),
    }
}

/// The constructor of a type with parts, and the parts.
fn parts(t: &Ty) -> Option<(String, Vec<&Ty>)> {
    Some(match t {
        Ty::List(x) => ("List".into(), vec![&**x]),
        Ty::Set(x) => ("Set".into(), vec![&**x]),
        Ty::Option(x) => ("Option".into(), vec![&**x]),
        Ty::Dict(k, v) => ("Dict".into(), vec![&**k, &**v]),
        Ty::Result(k, v) => ("Result".into(), vec![&**k, &**v]),
        Ty::Tuple(ts) => ("Tuple".into(), ts.iter().collect()),
        Ty::Coll(n, ts) => (format!("coll {n}"), ts.iter().collect()),
        Ty::Inst(n, ts) => (format!("inst {n}"), ts.iter().collect()),
        Ty::Foreign(n, ts) => (format!("ffi {n}"), ts.iter().collect()),
        Ty::Dyn(n, ts) => (format!("dyn {n}"), ts.iter().collect()),
        Ty::Fn(k, ps, r, e, _) => (
            format!("fn {} {} {}", k.par, k.once, e.is_some()),
            ps.iter().chain([&**r]).chain(e.as_deref()).collect(),
        ),
        _ => return None,
    })
}

impl Globals {
    /// The generic impl whose for-type matches `t` and that `keep` accepts, with the binding of
    /// its parameters. Overlap is refused (E220), so at most one impl of a trait matches.
    pub(crate) fn generic_impl(
        &self,
        t: &Ty,
        keep: impl Fn(&GenImpl) -> bool,
    ) -> Option<(&GenImpl, Vec<(String, Ty)>)> {
        self.generic_impls_of(t, keep).next()
    }

    /// Each generic impl of `t` that `keep` admits, with what it binds its parameters to.
    fn generic_impls_of(
        &self,
        t: &Ty,
        keep: impl Fn(&GenImpl) -> bool,
    ) -> impl Iterator<Item = (&GenImpl, Vec<(String, Ty)>)> {
        let nominal = matches!(t, Ty::Data(_) | Ty::Inst(..));
        let of = self
            .generic_impls
            .iter()
            .filter(move |i| nominal && keep(i));
        of.filter_map(move |i| {
            let mut map = Vec::new();
            i.for_ty.unify(t, &mut map);
            (i.for_ty.subst(&map) == *t).then_some((i, map))
        })
    }

    /// The trait of each generic impl that gives `t` a method `m`, and the signature there.
    pub(crate) fn generic_methods(&self, t: &Ty, m: &str) -> Vec<(String, Sig)> {
        let of = self.generic_impls_of(t, |i| i.methods.contains_key(m));
        of.map(|(i, map)| (i.tr.clone(), method_at(i, &map, m)))
            .collect()
    }

    /// Each `(argument, bound)` the impl that gives `t` its method `m` asks and `t` does not meet.
    pub(crate) fn generic_unmet(&self, t: &Ty, m: &str, scope: &Scope) -> Vec<(Ty, Bound)> {
        let Some((i, map)) = self.generic_impl(t, |i| i.methods.contains_key(m)) else {
            return Vec::new();
        };
        self.unmet_bounds(i, &map, scope)
    }

    /// Each `(argument, bound)` of generic impl `i`, at the binding `map`, that `scope` does not
    /// meet.
    pub(crate) fn unmet_bounds(
        &self,
        i: &GenImpl,
        map: &[(String, Ty)],
        scope: &Scope,
    ) -> Vec<(Ty, Bound)> {
        let mut out = Vec::new();
        for (n, bounds) in &i.tparams {
            let Some((_, a)) = map.iter().find(|(m, _)| m == n) else {
                continue;
            };
            for b in bounds.iter().map(|b| b.subst(map)) {
                if !self.holds(a, &b, scope) {
                    out.push((a.clone(), b));
                }
            }
        }
        out
    }

    /// A generic impl of `tr` matches `t` and its bounds hold for the matched arguments.
    pub(crate) fn generic_implements(&self, t: &Ty, tr: &str, scope: &Scope) -> bool {
        self.generic_impl(t, |i| i.tr == tr)
            .is_some_and(|(i, map)| self.unmet_bounds(i, &map, scope).is_empty())
    }

    /// The for-type and parameters of the generic impl at `at`.
    pub(crate) fn generic_head(&self, at: Span) -> Option<(&Ty, &Scope)> {
        let i = self.generic_impls.iter().find(|x| x.at == at)?;
        Some((&i.for_ty, &i.tparams))
    }
}

/// The signature of the method `m` of generic impl `i` at the binding `map`.
fn method_at(i: &GenImpl, map: &[(String, Ty)], m: &str) -> Sig {
    let mut s = i.methods[m].clone();
    s.tparams.drain(..i.tparams.len());
    s.rename_own_tparams(map, &[]);
    for (_, bounds) in &mut s.tparams {
        bounds.iter_mut().for_each(|b| *b = b.subst(map));
    }
    for p in &mut s.params {
        p.ty = p.ty.subst(map);
    }
    s.ret = s.ret.subst(map);
    s.fail = s.fail.map(|f| f.subst(map));
    s
}
