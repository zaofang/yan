//! A written impl against its trait in Yan Core (10.2, #4589), the one comparison of an impl with
//! the trait it implements, by the rules and with the messages the surfaces report them by.
//!
//! An impl's `unsafe` matches its trait's (R1288, E920 at the impl): the trait's own `unsafe`
//! where the module declares it (`Globals::traits`), else whether it is one of std's unsafe
//! traits (`yan_core::derive::STD_UNSAFE`). An impl of `Send` or `Sync` bounds a parameter by those
//! two and by what the type itself asks of it (R1606, E924). The for-type of an impl with type parameters is a
//! record, sum or newtype of the module in which every parameter appears (R1228, #4593); any
//! other, a bare parameter among them, is E299 at the impl, which is then compared with nothing
//! more, as the elaborator refuses it. An impl of a trait the module declares has exactly
//! the trait's methods (R1215, R1216, E298): each method it defines is one the trait declares,
//! defined once, with the trait's signature after substituting the for-type for `Self`, the
//! impl's associated types for `Self.A` and the impl's trait arguments for the trait's parameters
//! (R1245); the same type parameters, kinds and bounds, parameters (names, conventions and
//! types, `cap` parameters, the `uses` clause, among them), result, `from` and `fail`. A method's
//! own type parameters are compared by position, so the two may name them apart. A method with
//! the trait's signature is `unsafe` exactly when the trait's is (R1289). A signature without a
//! default body is defined, and each associated type fixed once, with no other. Each breach is
//! E298 at the method's name, or at the impl for what is missing or for an associated type, the
//! trait's signature labelled where it is no std declaration. Two impls of one trait whose
//! for-types and trait arguments unify overlap (R1229): E220 at the second, the first labelled.
//! An impl the package linker copied in from another module is that module's to check, and an
//! overlap of two modules' impls is reported once, by the elaborator at the trait's module's
//! impl (R1474), so only the module's own impls are compared here.

use std::collections::BTreeSet;

use yan_core::ast::{
    FnDef, Impl, Item, ItemKind, Module, Name, Named, Param, TArg, TParam, Trait, Type,
};
use yan_core::derive::STD_UNSAFE;
use yan_core::{subst, type_text};
use yan_diag::Diagnostic;

use crate::methods::assoc_env;
use crate::{Globals, default_policy, error, qualified};

pub(crate) fn check(g: &Globals, file: &str, src: &str, m: &Module, diags: &mut Vec<Diagnostic>) {
    let cx = Cx { g, file, src };
    // An impl the package linker copied from another module is reported by its own module, and
    // so is an overlap with one: the trait's module reports it once (R1474).
    let impls = (m.items.iter()).filter_map(|it| match &it.kind {
        ItemKind::Impl(i) if !it.span.is_pulled() => Some((it, i)),
        _ => None,
    });
    // The impls whose head stands (R1228): one refused is compared with nothing else.
    let mut heads: Vec<(&Item, &Impl)> = Vec::new();
    for (it, i) in impls {
        let tr = i.trait_.path.join(".");
        cx.unsafe_marker(it, i, &tr, diags);
        if !cx.head(it, i, &tr, diags) {
            continue;
        }
        cx.claim_bounds(it, i, &tr, diags);
        if let Some(t) = g.traits.get(&tr) {
            cx.conform(it, i, t, &tr, diags);
        }
        cx.overlap(&heads, it, i, &tr, diags);
        heads.push((it, i));
    }
}

struct Cx<'a, 'm> {
    g: &'a Globals<'m>,
    file: &'a str,
    src: &'a str,
}

impl Cx<'_, '_> {
    fn err(&self, tr: &str, code: &str, at: yan_diag::Span, msg: String) -> Diagnostic {
        error(
            self.file,
            self.src,
            &qualified(&self.g.module, tr),
            code,
            at,
            msg,
        )
    }

    /// `d` with trait signature `s` labelled, where its trait is no std declaration.
    fn declared(&self, tr: &str, s: &FnDef, d: Diagnostic) -> Diagnostic {
        match self.g.is_std_trait(tr) {
            true => d,
            false => d.with_label(s.name_span, yan_diag::message("E298.label_declared", &[])),
        }
    }

    /// E920 at the impl where its `unsafe` is not its trait's (R1288). A trait that is neither
    /// the module's nor std's is E200 (`bounds`), and has nothing to compare.
    fn unsafe_marker(&self, it: &Item, i: &Impl, tr: &str, diags: &mut Vec<Diagnostic>) {
        let unsafe_trait = match self.g.traits.get(tr) {
            Some(t) => t.is_unsafe,
            None if yan_core::derive::known_std(tr) => STD_UNSAFE.contains(&tr),
            None => return,
        };
        if i.is_unsafe != unsafe_trait {
            let msg = match unsafe_trait {
                true => yan_diag::message("E920", &[("tr", tr)]),
                false => yan_diag::message("E920.safe", &[("tr", tr)]),
            };
            diags.push(self.err(tr, "E920", it.span, msg));
        }
    }

    /// E924 at an impl of `Send` or `Sync` for each bound that is neither of the two nor one the
    /// type's declaration puts on that parameter (R1606). The auto traits are computed from the
    /// types alone (R1040), so a claim asks nothing else of them.
    fn claim_bounds(&self, it: &Item, i: &Impl, tr: &str, diags: &mut Vec<Diagnostic>) {
        let Type::Named(n) = &i.for_ty else { return };
        let own = self.g.decls.get(&n.path.join("."));
        let Some(d) = own.filter(|_| matches!(tr, "Send" | "Sync")) else {
            return;
        };
        for p in &i.tparams {
            let param =
                |a: &TArg| matches!(a, TArg::Type(Type::Named(x)) if x.path == [p.name.clone()]);
            let given = (n.args.iter().zip(&d.params)).filter(|(a, _)| param(a));
            let at =
                |b: &Named| type_text(&subst::apply(&Type::Named(b.clone()), &d.params, &n.args));
            let given: Vec<_> = given.flat_map(|(_, q)| q.bounds.iter().map(at)).collect();
            for b in &p.bounds {
                let auto = matches!(b.path.as_slice(), [b] if b == "Send" || b == "Sync");
                let b = type_text(&Type::Named(b.clone()));
                if !auto && !given.contains(&b) {
                    let ty = n.path.join(".");
                    let msg = yan_diag::message(
                        "E924",
                        &[("tr", tr), ("p", &p.name), ("b", &b), ("ty", &ty)],
                    );
                    diags.push(self.err(tr, "E924", it.span, msg));
                }
            }
        }
    }

    /// E299 at impl `i` with type parameters whose for-type is not a record, sum or newtype of
    /// the module in which every parameter appears (R1228), a bare parameter among them, with
    /// the elaborator's messages (`yan-elab` `genimpl`). A parameter that appears only in the
    /// trait arguments, a bound or an associated type does not appear in the for-type. False
    /// once reported.
    fn head(&self, it: &Item, i: &Impl, tr: &str, diags: &mut Vec<Diagnostic>) -> bool {
        if i.tparams.is_empty() {
            return true;
        }
        let msg = match &i.for_ty {
            Type::Named(n) if n.args.is_empty() && is_param(i, &n.path) => {
                yan_diag::message("genimpl.impl_bare_parameter", &[("p", &n.path.join("."))])
            }
            Type::Named(n) if self.nominal(&n.path) => {
                let Some(p) = (i.tparams.iter()).find(|p| !mentions(&i.for_ty, &p.name)) else {
                    return true;
                };
                yan_diag::message(
                    "genimpl.parameter_does_appear",
                    &[("n", &p.name), ("for_ty", &type_text(&i.for_ty))],
                )
            }
            t => yan_diag::message("genimpl.record_sum_newtype", &[("t", &type_text(t))]),
        };
        diags.push(self.err(tr, "E299", it.span, msg));
        false
    }

    /// Whether `path` names a record, sum or newtype the module declares (6.4).
    fn nominal(&self, path: &[Name]) -> bool {
        use yan_core::facts::Body;
        (self.g.decl(&path.join(".")))
            .is_some_and(|d| matches!(d.body, Body::Record(_) | Body::Sum(_) | Body::Newtype(_)))
    }

    /// E298 for each way impl `i` does not have exactly the methods and associated types of `t`
    /// (R1216, R1245, R1289).
    fn conform(&self, it: &Item, i: &Impl, t: &Trait, tr: &str, diags: &mut Vec<Diagnostic>) {
        let (own, _) = assoc_env(i);
        // The impl's trait arguments may name `Self` or `Self.A` themselves.
        let mut args = i.trait_.args.clone();
        subst::targs(&mut args, &own, &mut |_| {});
        let mut want = own.clone();
        want.extend(subst::env(&t.tparams, &args));
        for (k, f) in i.fns.iter().enumerate() {
            let name = f.path.join(".");
            let Some(sig) = t.sigs.iter().find(|s| s.path == f.path) else {
                let msg = yan_diag::message("E298.method", &[("name", &name), ("tr", tr)]);
                diags.push(self.err(tr, "E298", f.name_span, msg));
                continue;
            };
            if let Some(first) = i.fns[..k].iter().find(|g| g.path == f.path) {
                let msg = yan_diag::message("E298.defined_second_time_2", &[("name", &name)]);
                let label = yan_diag::message("E298.label_first_defined", &[]);
                let d = self.err(tr, "E298", f.name_span, msg);
                diags.push(d.with_label(first.name_span, label));
            } else if !same_signature((sig, &want), (f, &own)) {
                let msg = yan_diag::message(
                    "E298.does_signature_declares_2",
                    &[("name", &name), ("tr", tr)],
                );
                diags.push(self.declared(tr, sig, self.err(tr, "E298", f.name_span, msg)));
            } else if sig.is_unsafe != f.is_unsafe {
                let msg = match sig.is_unsafe {
                    true => yan_diag::message("E298.unsafe_method", &[("name", &name), ("tr", tr)]),
                    false => yan_diag::message("E298.safe_method", &[("name", &name), ("tr", tr)]),
                };
                diags.push(self.declared(tr, sig, self.err(tr, "E298", f.name_span, msg)));
            }
        }
        let methods = (t.sigs.iter())
            .filter(|s| s.body.is_none() && i.fns.iter().all(|f| f.path != s.path))
            .map(|s| format!("method `{}`", s.path.join(".")));
        let types = (t.assoc.iter())
            .filter(|a| i.assoc.iter().all(|(n, _)| n != *a))
            .map(|a| format!("type `{a}`"));
        let missing: Vec<String> = methods.chain(types).collect();
        if !missing.is_empty() {
            let msg = yan_diag::message(
                "E298.impl_does_define_2",
                &[("tr", tr), ("missing", &missing.join(", "))],
            );
            diags.push(self.err(tr, "E298", it.span, msg));
        }
        for (k, (n, _)) in i.assoc.iter().enumerate() {
            let msg = if !t.assoc.contains(n) {
                yan_diag::message("E298.associated_type", &[("n", n), ("tr", tr)])
            } else if i.assoc[..k].iter().any(|(m, _)| m == n) {
                yan_diag::message("E298.associated_type_defined", &[("n", n)])
            } else {
                continue;
            };
            diags.push(self.err(tr, "E298", it.span, msg));
        }
    }

    /// E220 at impl `i` where an earlier impl of its trait overlaps it (R1229): their for-types
    /// and trait arguments unify, each impl's type parameters free, whatever their bounds.
    fn overlap(
        &self,
        earlier: &[(&Item, &Impl)],
        it: &Item,
        i: &Impl,
        tr: &str,
        diags: &mut Vec<Diagnostic>,
    ) {
        let Some((first, _)) = earlier.iter().find(|(_, e)| overlaps(e, i)) else {
            return;
        };
        let for_ty = type_text(&i.for_ty);
        let msg = match i.tparams.is_empty() {
            true => yan_diag::message("E220.already_implements", &[("key", &for_ty), ("tr", tr)]),
            false => yan_diag::message(
                "E220.impl_overlaps_earlier",
                &[("tr", tr), ("for_ty", &for_ty)],
            ),
        };
        let label = yan_diag::message("E220.label_first_implemented", &[]);
        diags.push(
            self.err(tr, "E220", it.span, msg)
                .with_label(first.span, label),
        );
    }
}

/// Whether `path` is one of impl `i`'s type parameters.
fn is_param(i: &Impl, path: &[Name]) -> bool {
    matches!(path, [p] if i.tparams.iter().any(|q| q.name == *p))
}

/// Whether type parameter `p` appears in `t`: as a bare name, a type's or trait's argument, a
/// `Nat` argument's term, or a part of a tuple, function or union type.
fn mentions(t: &Type, p: &str) -> bool {
    let arg = |a: &TArg| match a {
        TArg::Type(t) => mentions(t, p),
        TArg::Nat(e) => (e.split(|c: char| !(c.is_alphanumeric() || c == '_'))).any(|w| w == p),
    };
    match t {
        Type::Named(n) | Type::Dyn(n) => {
            matches!(n.path.as_slice(), [q] if q == p) || n.args.iter().any(arg)
        }
        Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(|t| mentions(t, p)),
        Type::Fn(f) => {
            (f.params.iter()).any(|(_, t)| mentions(t, p))
                || mentions(&f.ret, p)
                || f.fail.as_deref().is_some_and(|t| mentions(t, p))
        }
        Type::Refined { ty, .. } => mentions(ty, p),
    }
}

/// Whether impls `a` and `b` are of one trait at arguments and for-types that unify (R1229). The
/// parameters of `b` are renamed apart from `a`'s first.
fn overlaps(a: &Impl, b: &Impl) -> bool {
    if a.trait_.path != b.trait_.path || a.trait_.args.len() != b.trait_.args.len() {
        return false;
    }
    let apart: Vec<TParam> = (b.tparams.iter())
        .map(|p| TParam {
            name: format!("{}'", p.name),
            ..p.clone()
        })
        .collect();
    let rename = renaming(&b.tparams, &apart);
    let read = |t: &Type| {
        let mut t = t.clone();
        subst::ty(&mut t, &rename, &mut |_| {});
        t
    };
    let ps: Vec<TParam> = a.tparams.iter().chain(&apart).cloned().collect();
    let mut env = subst::Env::new();
    let args = (a.trait_.args.iter().zip(&b.trait_.args)).all(|(x, y)| match (x, y) {
        (TArg::Type(x), TArg::Type(y)) => subst::unify(x, &read(y), &ps, &mut env),
        (x, y) => x == y,
    });
    args && subst::unify(&a.for_ty, &read(&b.for_ty), &ps, &mut env)
}

/// The substitution of the parameters `to` for `from`, by position.
fn renaming(from: &[TParam], to: &[TParam]) -> subst::Env {
    let named = |p: &TParam| {
        TArg::Type(Type::Named(yan_core::ast::Named {
            path: vec![p.name.clone()],
            args: Vec::new(),
        }))
    };
    (from.iter().zip(to))
        .map(|(f, t)| (f.name.clone(), named(t)))
        .collect()
}

/// Whether impl method `got`, read under `got_env`, has the signature of trait signature `want`,
/// read under `want_env` (R1216): its type parameters by position, of the same kind and bounds,
/// then its parameters, result, `from` and `fail`. Each type is compared by its canonical text
/// at the default policies, as a call compares two (`Cx::same_ty`); contracts are not compared.
fn same_signature(
    (want, want_env): (&FnDef, &subst::Env),
    (got, got_env): (&FnDef, &subst::Env),
) -> bool {
    if want.tparams.len() != got.tparams.len() || want.from != got.from {
        return false;
    }
    // Each side's own type parameters read as one positional name, which no written name is.
    let own: Vec<TParam> = (want.tparams.iter().enumerate())
        .map(|(k, p)| TParam {
            name: format!("'{k}"),
            ..p.clone()
        })
        .collect();
    let env = |base: &subst::Env, ps: &[TParam]| {
        let mut env = base.clone();
        env.extend(renaming(ps, &own));
        env
    };
    let (we, ge) = (env(want_env, &want.tparams), env(got_env, &got.tparams));
    let read = |t: &Type, env: &subst::Env| {
        let mut t = t.clone();
        subst::ty(&mut t, env, &mut |_| {});
        default_policy(&mut t);
        type_text(&t)
    };
    let bounds = |p: &TParam, env: &subst::Env| -> BTreeSet<String> {
        (p.bounds.iter())
            .map(|b| read(&Type::Named(b.clone()), env))
            .collect()
    };
    let tparams = (want.tparams.iter().zip(&got.tparams)).all(|(w, g)| {
        w.comptime == g.comptime && w.kind == g.kind && bounds(w, &we) == bounds(g, &ge)
    });
    let param = |p: &Param,
                 env: &subst::Env|
     -> (Option<(bool, yan_core::ast::Conv)>, Name, String) {
        match p {
            Param::Value {
                comptime,
                conv,
                name,
                ty,
            } => (Some((*comptime, *conv)), name.clone(), read(ty, env)),
            Param::Cap { name, ty } => (None, name.clone(), read(&Type::Named(ty.clone()), env)),
        }
    };
    let params = want.params.len() == got.params.len()
        && (want.params.iter().zip(&got.params)).all(|(w, g)| param(w, &we) == param(g, &ge));
    let fail = |f: &FnDef, env: &subst::Env| f.fail.as_ref().map(|t| read(t, env));
    tparams
        && params
        && read(&want.ret, &we) == read(&got.ret, &ge)
        && fail(want, &we) == fail(got, &ge)
}
