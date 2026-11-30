//! Supertraits (10.2, RFC 0112): `trait Ord: Eq` requires an impl of `Eq` of every type that
//! implements `Ord` (E296), so a bound on `Ord` satisfies `Eq` too. A trait that reaches itself
//! through its supertraits is E297.

use yan_hir as j;

use crate::ty::Ty;
use crate::{Cx, Globals, R, decorators, impl_trait, unsupported};

/// The supertraits of the std traits, which have no declaration (R1217).
const STD: [(&str, &[&str]); 1] = [("Ord", &["Eq"])];

impl Globals {
    /// The supertraits `tr` lists.
    fn supers_of(&self, tr: &str) -> Vec<String> {
        if let Some(s) = self.supers.get(tr) {
            return s.clone();
        }
        let std = STD
            .iter()
            .find(|(t, _)| *t == tr && !self.traits.contains_key(tr));
        std.map_or_else(Vec::new, |(_, s)| {
            s.iter().map(|s| (*s).to_owned()).collect()
        })
    }

    /// `tr` and each trait it requires, directly or through another, `tr` first.
    pub(crate) fn with_supers(&self, tr: &str) -> Vec<String> {
        let mut out = vec![tr.to_owned()];
        let mut k = 0;
        while k < out.len() {
            for s in self.supers_of(&out[k]) {
                if !out.contains(&s) {
                    out.push(s);
                }
            }
            k += 1;
        }
        out
    }

    /// A bound on trait `have` satisfies trait `want`.
    pub(crate) fn implies(&self, have: &str, want: &str) -> bool {
        have == want || self.with_supers(have).iter().any(|t| t == want)
    }
}

/// Records the supertraits of `t`.
pub(crate) fn declare(g: &mut Globals, t: &j::Trait) -> R<()> {
    let mut supers = Vec::new();
    for p in &t.supers {
        let [s] = p.as_slice() else {
            return unsupported(yan_diag::message("E017.supertrait_another_module", &[]));
        };
        supers.push(s.clone());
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
                let supers = g.supers_of(&tr);
                if supers.is_empty() {
                    continue;
                }
                let (for_ty, scope) = match g.generic_head(it.span) {
                    Some((t, scope)) => (t.clone(), scope),
                    None if i.tparams.is_empty() => (g.ty(&i.for_ty, cx, it.span)?, &[][..]),
                    // Refused when it was collected.
                    None => continue,
                };
                for s in supers.iter().filter(|s| !g.implements(&for_ty, s, scope)) {
                    cx.err(
                        "E296",
                        it.span,
                        &tr,
                        yan_diag::message(
                            "E296",
                            &[("for_ty", &for_ty.to_string()), ("tr", &tr), ("s", s)],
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
                    for s in g.supers_of(tr) {
                        if !g.implements(&ty, &s, &[]) {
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
