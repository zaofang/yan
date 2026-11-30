//! Supertraits (10.2, RFC 0112): `trait Ord: Eq` requires an impl of `Eq` of every type that
//! implements `Ord` (E296), so a bound on `Ord` satisfies `Eq` too. A trait that reaches itself
//! through its supertraits is E297.

use yan_hir as j;

use crate::{Cx, Globals, R, decorators, impl_trait, unsupported};

impl Globals {
    /// `tr` and each trait it requires, directly or through another, `tr` first.
    pub(crate) fn with_supers(&self, tr: &str) -> Vec<String> {
        let mut out = vec![tr.to_owned()];
        let mut k = 0;
        while k < out.len() {
            for s in self.supers.get(&out[k]).into_iter().flatten() {
                if !out.contains(s) {
                    out.push(s.clone());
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
            return unsupported("a supertrait of another module");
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
                        cx.err("E200", it.span, &t.name, format!("unresolved trait `{s}`"));
                    } else if g.implies(s, &t.name) {
                        cx.err(
                            "E297",
                            it.span,
                            &t.name,
                            format!("`{}` is its own supertrait, through `{s}`", t.name),
                        );
                    }
                }
            }
            j::ItemKind::Impl(i) => {
                let Some(tr) = impl_trait(i) else { continue };
                let Some(supers) = g.supers.get(&tr) else {
                    continue;
                };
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
                        format!("`{for_ty}` implements `{tr}` without its supertrait `{s}`"),
                    );
                }
            }
            _ => {}
        }
    }
    Ok(())
}
