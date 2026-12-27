//! Whether a function value can stand where a function type is expected: the one comparison of
//! two function types in Yan Core. The kinds are related by subtyping, `par` below plain below
//! `once` (R815); the parameters are contravariant and the result covariant (R815), each
//! parameter taking the expected convention; the failure is covariant (R1506); a function
//! type's `uses` is covariant too, so a value whose type names a capability stands only where
//! the expected type names it as well, since a call passes what the callee's type names and no
//! more (7.2, RFC 0229). All of it holds at any depth.

use super::body_caps::called;
use super::{Cx, default_policy};
use yan_core::ast::{Closure, FnType, Name, Named, Param, TArg, Type};
use yan_core::failing::injects;
use yan_core::{subst, type_text};
use yan_diag::Span;

/// Where a value of type `got` cannot stand for `want` by its kind, the message key, whose code
/// is its prefix: the kinds are related by subtyping, `par` below plain below `once` (R815), so
/// a `once` value where a plain one is expected is E328 (R815) and a plain one where a `par` one
/// is expected is E201 (R1291); a function type's parameters are contravariant and its result
/// covariant, at any depth. `None` where it fits, or where either is not a function type.
fn kind_misfit(want: &Type, got: &Type) -> Option<&'static str> {
    let (Type::Fn(w), Type::Fn(g)) = (want, got) else {
        return None;
    };
    if g.once && !w.once {
        return Some("E328.once_where_plain");
    }
    if w.par && !g.par {
        return Some("E201.plain_where_par");
    }
    let nested = (w.params.iter().zip(&g.params))
        .find_map(|((_, wp), (_, gp))| kind_misfit(gp, wp))
        .or_else(|| kind_misfit(&w.ret, &g.ret))?;
    Some(match nested {
        "E328.once_where_plain" | "E328.once_nested" => "E328.once_nested",
        _ => "E201.par_nested",
    })
}

/// The code of a message key: E328 for the `once` step of the kind order, E201 for the rest.
fn code_of(key: &'static str) -> &'static str {
    if key.starts_with("E328.") {
        "E328"
    } else {
        "E201"
    }
}

/// The part of a function type by which a value of it cannot stand where another is expected.
#[derive(Clone, Copy)]
enum Part {
    /// Another number of parameters, another convention, or a parameter that does not take
    /// what a call through the expected type passes.
    Params,
    /// A result that is not one the expected type returns.
    Result,
    /// A failure the expected type's `fail` does not admit (R1506).
    Fail,
}

/// How [`shape_misfit`] compares: `same` compares two types that are not both function types,
/// and `loose` leaves conventions and failures uncompared, for a function type a std
/// declaration writes as `Callable`, which spells neither (`std_call::params_in`).
struct Cmp<'a> {
    same: &'a dyn Fn(&Type, &Type) -> bool,
    loose: bool,
}

/// Where a value of type `got` cannot stand for `want` by its parameters, result or failure,
/// the part at the top of `got` where it does not, at any depth below. `None` where it fits, or
/// where either is not a function type.
fn shape_misfit(want: &Type, got: &Type, cmp: &Cmp<'_>) -> Option<Part> {
    let (Type::Fn(w), Type::Fn(g)) = (want, got) else {
        return None;
    };
    // A call through `want` passes what `want`'s parameters take, so each of `got`'s must take
    // it: parameters are contravariant.
    let params = w.params.len() != g.params.len()
        || (w.params.iter().zip(&g.params))
            .any(|((wc, wp), (gc, gp))| (wc != gc && !cmp.loose) || !fits_at(gp, wp, cmp));
    if params {
        return Some(Part::Params);
    }
    if !fits_at(&w.ret, &g.ret, cmp) {
        return Some(Part::Result);
    }
    match (&w.fail, &g.fail) {
        _ if cmp.loose => None,
        (_, None) => None,
        (Some(wf), Some(gf)) if injects(wf, gf) => None,
        _ => Some(Part::Fail),
    }
}

/// Whether a value of type `got` can stand where `want` is expected below a function type: by
/// [`shape_misfit`] where both are function types, else by `cmp.same`. The kind and `uses` are
/// compared by [`kind_misfit`] and [`uses_misfit`].
fn fits_at(want: &Type, got: &Type, cmp: &Cmp<'_>) -> bool {
    match (want, got) {
        (Type::Fn(_), Type::Fn(_)) => shape_misfit(want, got, cmp).is_none(),
        _ => (cmp.same)(want, got),
    }
}

/// Where a value of type `got` cannot stand for `want` by `uses` (RFC 0229 D1), a capability
/// `got` names that `want` does not, and whether it is met through a parameter or the result
/// rather than at the top. `uses none` and no `uses` name none. `top` is false for a closure
/// literal, whose own `uses` is what it captures, checked at its callee as a capture (R1025).
fn uses_misfit(want: &Type, got: &Type, top: bool) -> Option<(Name, bool)> {
    let (Type::Fn(w), Type::Fn(g)) = (want, got) else {
        return None;
    };
    if top && let Some(cap) = called(g).iter().find(|c| !called(w).contains(c)) {
        return Some((cap.clone(), false));
    }
    let param =
        (w.params.iter().zip(&g.params)).find_map(|((_, wp), (_, gp))| uses_misfit(gp, wp, true));
    let nested = param.or_else(|| uses_misfit(&w.ret, &g.ret, true));
    nested.map(|(cap, _)| (cap, true))
}

/// The function type a closure literal declares, for the comparisons of this module.
fn closure_ty(c: &Closure) -> Type {
    Type::Fn(FnType {
        par: false,
        once: c.once,
        params: c
            .params
            .iter()
            .filter_map(|p| match p {
                Param::Value { conv, ty, .. } => Some((*conv, ty.clone())),
                Param::Cap { .. } => None,
            })
            .collect(),
        ret: Box::new(c.ret.clone()),
        uses: c.uses.clone(),
        fail: c.fail.clone().map(Box::new),
    })
}

/// `t` below its refinements.
fn unrefined(t: &Type) -> &Type {
    match t {
        Type::Refined { ty, .. } => unrefined(ty),
        t => t,
    }
}

impl Cx<'_, '_> {
    /// The type of the value `n` names: its binding's, else, for a module function that is not
    /// generic, the function type of its signature, its `cap` parameters named in `uses` as a
    /// call of it passes them (7.2).
    pub(super) fn named_value_ty(&self, n: &Name) -> Option<Type> {
        if let Some(b) = self.env.get(n) {
            return b.ty.clone();
        }
        let (_, f) = self.g.function(n)?;
        if !f.tparams.is_empty() {
            return None;
        }
        let caps: Vec<Name> = (f.params.iter())
            .filter_map(|p| match p {
                Param::Cap { name, .. } => Some(name.clone()),
                Param::Value { .. } => None,
            })
            .collect();
        Some(Type::Fn(FnType {
            par: false,
            once: false,
            params: (f.params.iter())
                .filter_map(|p| match p {
                    Param::Value { conv, ty, .. } => Some((*conv, ty.clone())),
                    Param::Cap { .. } => None,
                })
                .collect(),
            ret: Box::new(f.ret.clone()),
            uses: (!caps.is_empty()).then_some(yan_core::ast::CapSet::Names(caps)),
            fail: f.fail.clone().map(Box::new),
        }))
    }

    /// Whether a value of type `got` has the type `want` where neither is compared by
    /// subtyping: below a function type, a parameter's or a result's type that is not itself a
    /// function type. Refinements are not compared, and `Never` fits either way, as at a
    /// binding (`Cx::fits`). A name in `free` is a type parameter of the callee that the call
    /// leaves to inference, which fits any type.
    fn same_ty(&self, want: &Type, got: &Type, free: &[Name]) -> bool {
        // `Self` is this body's impl's, unless it is the callee's (`free`).
        let env = match free.iter().any(|p| p == "Self") {
            true => subst::Env::new(),
            false => self.g.methods.self_env(&self.key),
        };
        let read = |t: &Type| {
            let mut t = unrefined(t).clone();
            subst::ty(&mut t, &env, &mut |_| {});
            default_policy(&mut t);
            t
        };
        let (w, g) = (read(want), read(got));
        same_read(&w, &g, free)
    }

    /// E201 where `got`, the type of the function value `n`, cannot stand where the function
    /// type `want` is expected: a value that is not a function, or one whose parameters, result
    /// or failure do not fit (R815, R1506). Before those, E328 where it is `once` where a plain
    /// kind is expected (R815) and E201 where it is plain where a `par` kind is (R1291). Else
    /// E201 where its type names a capability in `uses` that `want` does not, at the top or
    /// through a parameter or the result (RFC 0229 D1): a caller of `want` passes only what
    /// `want` names (7.2). `free` as [`Cx::same_ty`] has it; `std` where `want` is a function
    /// type a std declaration writes, whose conventions and failure are not compared.
    pub(super) fn fn_value_fits(
        &mut self,
        want: &Type,
        got: &Type,
        n: &str,
        at: Span,
        (free, std): (&[Name], bool),
    ) {
        let got = unrefined(got);
        if !matches!(got, Type::Fn(_)) {
            if type_text(got) != "Never" {
                let (w, g) = (type_text(want).to_string(), type_text(got).to_string());
                let msg = yan_diag::message("E201.expected_found", &[("want", &w), ("got", &g)]);
                self.err("E201", at, msg);
            }
            return;
        }
        let same = |w: &Type, g: &Type| self.same_ty(w, g, free);
        let cmp = Cmp {
            same: &same,
            loose: std,
        };
        let shape = shape_misfit(want, got, &cmp);
        if let Some(key) = kind_misfit(want, got) {
            self.err(code_of(key), at, yan_diag::message(key, &[("n", n)]));
        } else if let Some(part) = shape {
            let key = match part {
                Part::Params => "E201.fn_value_params",
                Part::Result => "E201.fn_value_result",
                Part::Fail => "E201.fn_value_fail",
            };
            let (w, g) = (type_text(want).to_string(), type_text(got).to_string());
            let msg = yan_diag::message(key, &[("n", n), ("want", &w), ("got", &g)]);
            self.err("E201", at, msg);
        } else if let Some((cap, nested)) = uses_misfit(want, got, true) {
            let key = if nested {
                "E201.uses_nested"
            } else {
                "E201.uses_where_unnamed"
            };
            let msg = yan_diag::message(key, &[("n", n), ("cap", &cap.to_string())]);
            self.err("E201", at, msg);
        }
    }

    /// As [`Cx::fn_value_fits`] for a closure literal bound where `want` is expected. A
    /// literal takes the `par` prefix of the type it is bound at, its captures checked where it
    /// goes (R1291, R1292). Its own `uses` is what it captures, checked as a capture where it
    /// goes (R1025, RFC 0229 D2), so only its parameters and result are compared by `uses`. Its
    /// own `fail` is its failure (R1200), compared where `want` has a `fail` (R1506); bound at a
    /// type without `fail`, the closure is fail-transparent and carries its failure outside its
    /// type (4.6, R1339), checked where it escapes (E426).
    pub(super) fn fn_literal_fits(&mut self, want: &Type, c: &Closure, at: Span) {
        let got = closure_ty(c);
        let mut own = got.clone();
        if let (Type::Fn(f), Type::Fn(w)) = (&mut own, want) {
            f.par = w.par;
            if w.fail.is_none() {
                f.fail = None;
            }
        }
        let same = |w: &Type, g: &Type| self.same_ty(w, g, &[]);
        let cmp = Cmp {
            same: &same,
            loose: false,
        };
        let shape = shape_misfit(want, &own, &cmp);
        if let Some(key) = kind_misfit(want, &own) {
            let key = match key {
                "E328.once_where_plain" => "E328.once_literal_where_plain",
                "E328.once_nested" => "E328.once_literal_nested",
                _ => "E201.par_literal_nested",
            };
            self.err(code_of(key), at, yan_diag::message(key, &[]));
        } else if let Some(part) = shape {
            let key = match part {
                Part::Params => "E201.fn_literal_params",
                Part::Result => "E201.fn_literal_result",
                Part::Fail => "E201.fn_literal_fail",
            };
            let (w, g) = (type_text(want).to_string(), type_text(&got).to_string());
            let msg = yan_diag::message(key, &[("want", &w), ("got", &g)]);
            self.err("E201", at, msg);
        } else if let Some((cap, _)) = uses_misfit(want, &got, false) {
            let msg = yan_diag::message("E201.uses_literal_nested", &[("cap", &cap.to_string())]);
            self.err("E201", at, msg);
        }
    }
}

/// [`Cx::same_ty`] on types already read at the impl's `Self` and default policies: equal by
/// their canonical text, a type parameter in `free` on either side, as contravariance puts the
/// expected type's parameters on the other, fitting any, and `Never` fitting either way.
/// Type arguments are compared the same way, so a function type inside one is equal only to an
/// equal one: a type argument is neither co- nor contravariant.
fn same_read(w: &Type, g: &Type, free: &[Name]) -> bool {
    let (w, g) = (unrefined(w), unrefined(g));
    if type_text(w) == "Never" || type_text(g) == "Never" {
        return true;
    }
    if free.is_empty() {
        return type_text(w) == type_text(g);
    }
    // A type parameter, or an associated type of one (`Self.A`).
    let is_free = |t: &Type| {
        matches!(t, Type::Named(Named { path, args }) if args.is_empty()
            && path.first().is_some_and(|p| free.contains(p)))
    };
    if is_free(w) || is_free(g) {
        return true;
    }
    match (w, g) {
        (Type::Named(a), Type::Named(b)) | (Type::Dyn(a), Type::Dyn(b)) => {
            a.path == b.path
                && a.args.len() == b.args.len()
                && (a.args.iter().zip(&b.args)).all(|(x, y)| match (x, y) {
                    (TArg::Type(x), TArg::Type(y)) => same_read(x, y, free),
                    (TArg::Nat(x), TArg::Nat(y)) => x == y,
                    _ => false,
                })
        }
        (Type::Tuple(a), Type::Tuple(b)) | (Type::Union(a), Type::Union(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(x, y)| same_read(x, y, free))
        }
        (Type::Fn(a), Type::Fn(b)) => {
            (a.par, a.once, &a.uses) == (b.par, b.once, &b.uses)
                && a.params.len() == b.params.len()
                && (a.params.iter().zip(&b.params))
                    .all(|((ac, at), (bc, bt))| ac == bc && same_read(at, bt, free))
                && same_read(&a.ret, &b.ret, free)
                && match (&a.fail, &b.fail) {
                    (None, None) => true,
                    (Some(x), Some(y)) => same_read(x, y, free),
                    _ => false,
                }
        }
        _ => type_text(w) == type_text(g),
    }
}
