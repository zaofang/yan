//! The trait a bound names (10.1, 10.2): a bound on a type parameter of a function, an impl or a
//! type, a supertrait, and the trait an impl header implements, names a trait the module declares
//! or one the compiler derives (an impl header also one std declares or knows by name),
//! E200 otherwise. Each name is checked here once, at the item that writes it, whatever reads it
//! later; a signature is elaborated again for each instance, so the check is not in [`crate::sig`].

use yan_diag::Span;
use yan_hir as j;

use crate::ty::Ty;
use crate::{Cx, Globals, R, decorators, derived, impls, trait_args};

impl Globals {
    /// `tr` names a trait: one the module declares, before or after the bound (one of another
    /// module is copied in as `m.Tr`), or one the compiler derives. The linker leaves a path of
    /// several names only when it resolves to no item, so such a path names none.
    pub(crate) fn names_trait(&self, tr: &str) -> bool {
        self.trait_params.contains_key(tr) || decorators::DERIVABLE.contains(&tr)
    }

    /// The trait impl `i` implements is one: a trait [`Self::names_trait`] accepts, a trait the
    /// std sources declare (`Sched`, `Concurrent`), or a std trait known by name alone. An impl
    /// of none is E200 in [`check`] and has no methods to collect or lower.
    pub(crate) fn impl_names_trait(&self, i: &j::Impl) -> bool {
        let tr = i.trait_.join(".");
        self.names_trait(&tr)
            || yan_std::registry::is_trait(&tr)
            || STD_IMPLS.contains(&tr.as_str())
            || impls::STD_UNSAFE.contains(&tr.as_str())
    }
}

/// The std traits an impl implements that no std source declares, besides the `unsafe` ones
/// (R1288) and the derivable ones: `Index[K]` (RFC 0115 D4), `Drop` (R343) and `Exit` (R430).
const STD_IMPLS: [&str; 3] = ["Index", "Drop", "Exit"];

/// E200 at `at`: `name` is a trait nothing declares.
pub(crate) fn unresolved(cx: &mut Cx, at: Span, item: &str, name: &str) {
    cx.err(
        "E200",
        at,
        item,
        yan_diag::message("E200.unresolved_trait", &[("s", name)]),
    );
}

/// The arguments of a bound or a supertrait on `tr`, checked against the trait's parameters
/// (E343). A trait that is not one has no parameters to check them against: it is E200 in
/// [`check`], and its arguments are only elaborated.
pub(crate) fn args(
    g: &Globals,
    tr: &str,
    args: &[j::Type],
    std: &str,
    at: Span,
    cx: &mut Cx,
) -> R<Vec<Ty>> {
    if g.names_trait(tr) {
        return trait_args(g, tr, args, std, at, cx);
    }
    args.iter().map(|a| g.ty(a, cx, at)).collect()
}

/// E200 for each bound and impl header of the module that names no trait, once per name.
pub(crate) fn check(g: &Globals, m: &j::Module, cx: &mut Cx) {
    for it in &m.items {
        match &it.kind {
            j::ItemKind::Func(f) | j::ItemKind::Lemma(f) | j::ItemKind::Sub(f) => func(g, f, cx),
            j::ItemKind::Record(r) => tparams(g, &r.tparams, it.span, &r.name, cx),
            j::ItemKind::Type(t) => tparams(g, &t.tparams, it.span, &t.name, cx),
            j::ItemKind::Trait(t) => {
                // The trait's own parameters take no bounds (E017 when they were collected).
                bounds(g, &t.supers, it.span, &t.name, cx);
                for (_, f) in t.sigs.iter().chain(t.derived.iter().flatten()) {
                    func(g, f, cx);
                }
            }
            // The impl a `@derive` makes copies the type's bounds and the trait's block.
            j::ItemKind::Impl(_) if derived::site(it, cx).is_some() => {}
            j::ItemKind::Impl(i) => {
                let tr = i.trait_.join(".");
                if !g.impl_names_trait(i) {
                    unresolved(cx, it.span, &tr, &tr);
                }
                tparams(g, &i.tparams, it.span, &tr, cx);
                for (_, f) in i.fns.iter().chain(&i.subs) {
                    func(g, f, cx);
                }
            }
            _ => {}
        }
    }
}

fn func(g: &Globals, f: &j::FuncDef, cx: &mut Cx) {
    tparams(g, &f.tparams, f.name_span, &f.name, cx);
}

fn tparams(g: &Globals, ps: &[j::TParam], at: Span, item: &str, cx: &mut Cx) {
    for p in ps {
        if let j::TParam::Type { bounds: bs, .. } = p {
            bounds(g, bs, at, item, cx);
        }
    }
}

fn bounds(g: &Globals, bs: &[j::Bound], at: Span, item: &str, cx: &mut Cx) {
    for b in bs {
        if let j::Bound::Path { path, .. } = b {
            let tr = path.join(".");
            if !g.names_trait(&tr) {
                unresolved(cx, at, item, &tr);
            }
        }
    }
}
