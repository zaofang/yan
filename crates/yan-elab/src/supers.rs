//! Supertraits (10.2, RFC 0112): `trait Ord: Eq` requires an impl of `Eq` of every type that
//! implements `Ord` (E296), so a bound on `Ord` satisfies `Eq` too. A trait that reaches itself
//! through its supertraits is E297. A supertrait is written as a bound is (RFC 0123 D2): its
//! arguments may name `Self` and the parameters of the trait that lists it.

use yan_diag::Span;
use yan_hir as j;

use crate::ty::Ty;
use crate::tybounds::Bound;
use crate::{Cx, Globals, R, decorators, impl_trait, trait_args};

/// The supertraits of the std traits, which have no declaration (R1217).
const STD: [(&str, &[&str]); 1] = [("Ord", &["Eq"])];

impl Globals {
    /// The supertraits `tr` lists, as written: in terms of `Self` and the parameters of `tr`.
    fn supers_of(&self, tr: &str) -> Vec<Bound> {
        if let Some(s) = self.supers.get(tr) {
            return s.clone();
        }
        let std = STD
            .iter()
            .find(|(t, _)| *t == tr && !self.traits.contains_key(tr));
        std.map_or_else(Vec::new, |(_, s)| {
            s.iter().map(|s| Bound::plain(*s)).collect()
        })
    }

    /// The supertraits of `b` as type `t` holds it, each at its arguments.
    fn supers_at(&self, b: &Bound, t: &Ty) -> Vec<Bound> {
        let mut map = vec![("Self".to_owned(), t.clone())];
        let ps = self.trait_params.get(&b.tr).into_iter().flatten();
        map.extend(ps.cloned().zip(b.args.iter().cloned()));
        let supers = self.supers_of(&b.tr);
        supers.iter().map(|s| s.subst(&map)).collect()
    }

    /// `b` as type `t` holds it and each trait it requires, directly or through another, each
    /// at its arguments, `b` first.
    pub(crate) fn with_supers(&self, b: &Bound, t: &Ty) -> Vec<Bound> {
        let mut out = vec![b.clone()];
        let mut k = 0;
        while k < out.len() {
            for s in self.supers_at(&out[k], t) {
                // A trait that reaches itself is E297; its arguments could grow without end.
                if !out.contains(&s) && !self.implies(&s.tr, &out[k].tr) {
                    out.push(s);
                }
            }
            k += 1;
        }
        out
    }

    /// A bound on trait `have` satisfies trait `want`, whatever the arguments.
    pub(crate) fn implies(&self, have: &str, want: &str) -> bool {
        let mut seen = vec![have.to_owned()];
        let mut k = 0;
        while k < seen.len() {
            if seen[k] == want {
                return true;
            }
            for s in self.supers_of(&seen[k]) {
                if !seen.contains(&s.tr) {
                    seen.push(s.tr);
                }
            }
            k += 1;
        }
        false
    }
}

/// Records the supertraits of `t`, with `Self` and the parameters of `t` in scope. The linker
/// leaves a path of several names only when it resolves to no item, so the joined path is a
/// trait nothing declares (E200 in `check`).
pub(crate) fn declare(g: &mut Globals, t: &j::Trait, at: Span, cx: &mut Cx) -> R<()> {
    let mut supers = Vec::new();
    for s in &t.supers {
        let j::Bound::Path { path, args } = s else {
            continue;
        };
        let tr = path.join(".");
        let args = trait_args(g, &tr, args, "E017.supertrait_arguments_undeclared", at, cx)?;
        supers.push(Bound { tr, args });
    }
    if !supers.is_empty() {
        g.supers.insert(t.name.clone(), supers);
    }
    Ok(())
}

/// Checks the supertraits of the module once its traits and impls are known.
pub(crate) fn check(g: &Globals, m: &j::Module, cx: &mut Cx) -> R<()> {
    for it in &m.items {
        match &it.kind {
            j::ItemKind::Trait(t) => {
                for s in g.supers.get(&t.name).into_iter().flatten() {
                    let s = &s.tr;
                    if !g.traits.contains_key(s) && !decorators::DERIVABLE.contains(&s.as_str()) {
                        cx.err(
                            "E200",
                            it.span,
                            &t.name,
                            yan_diag::message("E200.unresolved_trait", &[("s", s)]),
                        );
                    } else if g.implies(s, &t.name) {
                        cx.err(
                            "E297",
                            it.span,
                            &t.name,
                            yan_diag::message("E297", &[("name", &t.name), ("s", s)]),
                        );
                    }
                }
            }
            j::ItemKind::Impl(i) => {
                let Some(tr) = impl_trait(i) else { continue };
                if g.supers_of(&tr).is_empty() {
                    continue;
                }
                let (for_ty, scope) = match g.generic_head(it.span) {
                    Some((t, scope)) => (t.clone(), scope),
                    None if i.tparams.is_empty() => (g.ty(&i.for_ty, cx, it.span)?, &[][..]),
                    // Refused when it was collected.
                    None => continue,
                };
                let args = g.impls.get(&(tr.clone(), for_ty.to_string()));
                let held = Bound {
                    tr,
                    args: args.cloned().unwrap_or_default(),
                };
                let supers = g.supers_at(&held, &for_ty);
                for s in supers.iter().filter(|s| !g.holds(&for_ty, s, scope)) {
                    cx.err(
                        "E296",
                        it.span,
                        &held.tr,
                        yan_diag::message(
                            "E296",
                            &[
                                ("for_ty", &for_ty.to_string()),
                                ("tr", &held.text(cx.yn)),
                                ("s", &s.text(cx.yn)),
                            ],
                        ),
                    );
                }
            }
            // A derive of a trait with a `derived` block is an impl by now; a std derive is not.
            j::ItemKind::Record(_) | j::ItemKind::Type(_) => {
                let name = it.kind.name();
                let ty = Ty::Data(name.to_owned());
                let args = it.decorators.iter().filter(|d| d.path == ["derive"]);
                for a in args.flat_map(|d| d.args.iter().flatten()) {
                    let j::ArgKind::Expr(j::Expr {
                        kind: j::ExprKind::Name(tr),
                        ..
                    }) = &a.kind
                    else {
                        continue;
                    };
                    if g.traits.contains_key(tr) {
                        continue;
                    }
                    for s in g.supers_of(tr).iter().map(|s| &s.tr) {
                        if !g.implements(&ty, s, &[]) {
                            cx.err(
                                "E296",
                                a.span,
                                name,
                                yan_diag::message(
                                    "E296.implements_without_supertrait",
                                    &[
                                        ("name", name),
                                        ("tr", &tr.to_string()),
                                        ("s", &s.to_string()),
                                    ],
                                ),
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}
