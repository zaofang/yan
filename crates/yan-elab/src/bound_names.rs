//! The trait a bound names (10.1, 10.2): a bound on a type parameter of a function, an impl or a
//! type, a supertrait, and the trait an impl header implements, names a trait the module declares
//! or one the compiler derives (an impl header also one std declares or knows by name),
//! E200 otherwise. Each name is checked here once, at the item that writes it, whatever reads it
//! later; a signature is elaborated again for each instance, so the check is not in [`crate::sig`].

use yan_diag::Span;
use yan_hir as j;

use crate::ty::Ty;
use crate::tybounds::Scope;
use crate::{Cx, Globals, R, decorators, derived, impls, refuse, trait_args};

impl Globals {
    /// `tr` names a trait: one the module declares, before or after the bound (one of another
    /// module is copied in as `m.Tr`), or one the compiler derives. The linker leaves a path of
    /// several names only when it resolves to no item, so such a path names none.
    pub(crate) fn names_trait(&self, tr: &str) -> bool {
        self.trait_params.contains_key(tr) || decorators::DERIVABLE.contains(&tr)
    }

    /// `tr` is a trait a bound, a supertrait or an impl header may name: one
    /// [`Self::names_trait`] accepts, one the std sources declare (`Sched`, `Concurrent`), or a
    /// std trait known by name alone (`Drop`, `Send`). Anything else is E200 in [`check`].
    pub(crate) fn knows_trait(&self, tr: &str) -> bool {
        self.names_trait(tr)
            || crate::stdlib::std_trait(tr).is_some()
            || STD_IMPLS.iter().any(|(t, _)| *t == tr)
            || impls::STD_UNSAFE.contains(&tr)
    }

    /// The first trait a bound on type parameter `t` names that std declares or knows by name
    /// alone and that gives `m` no signature here: one with no declaration (`Drop`, `Index`), or
    /// a method of a std source's trait beyond what the elaborator supports. A value of type `t`
    /// cannot call `m` through it (E017, #2140 item 13, #2668).
    pub(crate) fn std_bound(&self, t: &Ty, m: &str, scope: &Scope) -> Option<String> {
        let Ty::Param(p) = t else { return None };
        let (_, bs) = scope.iter().find(|(n, _)| n == p)?;
        let b = bs.iter().find(|b| {
            !self.names_trait(&b.tr)
                && self.knows_trait(&b.tr)
                && crate::std_traits::unsigned(self, &b.tr, m)
        })?;
        Some(b.tr.clone())
    }

    /// The trait impl `i` implements is one [`Self::knows_trait`] accepts. An impl of none is
    /// E200 in [`check`] and has no methods to collect or lower.
    pub(crate) fn impl_names_trait(&self, i: &j::Impl) -> bool {
        self.knows_trait(&i.trait_.join("."))
    }
}

/// The std traits an impl implements that no std source declares, besides the `unsafe` ones
/// (R1288) and the derivable ones, with the number of their parameters: `Index[K]` (RFC 0115
/// D4) and `Drop` (R343). `Exit` (R430) is declared in `std.result` (#2691 item 2).
const STD_IMPLS: [(&str, usize); 2] = [("Index", 1), ("Drop", 0)];

/// Whether `tr` is a std trait with functions and no declaration of its own: `Index`, `Drop`.
pub(crate) fn std_impl(tr: &str) -> bool {
    STD_IMPLS.iter().any(|(t, _)| *t == tr)
}

/// The number of parameters of `tr`, a trait std declares or knows by name alone: those of
/// [`STD_IMPLS`], none otherwise (no trait of the std sources, nor `Send` or `Sync`, has any).
fn std_params(tr: &str) -> usize {
    STD_IMPLS
        .iter()
        .find(|(t, _)| *t == tr)
        .map_or(0, |(_, n)| *n)
}

/// E343 when a trait that takes `takes` type arguments is named with `given` (R1245).
pub(crate) fn arity(tr: &str, given: usize, takes: usize, at: Span) -> R<()> {
    if given == takes {
        return Ok(());
    }
    let msg = yan_diag::message(
        "E343",
        &[
            ("tr", tr),
            ("given", &given.to_string()),
            ("takes", &takes.to_string()),
        ],
    );
    refuse("E343", msg).map_err(|e| e.at(at))
}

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
/// (E343), a std trait's among them. A trait that is not one has no parameters to check them
/// against: it is E200 in [`check`], and its arguments are only elaborated.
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
    if g.knows_trait(tr) {
        arity(tr, args.len(), std_params(tr), at)?;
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
        if let j::TParam::Type { name, bounds: bs } = p {
            // A type the module names resolves before a type parameter, so one named like it
            // would read as the type: shadowing, E230 (R519, #3495).
            if g.records.contains_key(name)
                || g.sums.contains_key(name)
                || g.aliases.contains_key(name)
                || g.newtypes.contains(name)
            {
                let msg = yan_diag::message("E230.type_parameter", &[("n", name)]);
                cx.err("E230", at, item, msg);
            }
            bounds(g, bs, at, item, cx);
        }
    }
}

fn bounds(g: &Globals, bs: &[j::Bound], at: Span, item: &str, cx: &mut Cx) {
    for b in bs {
        if let j::Bound::Path { path, .. } = b {
            let tr = path.join(".");
            if !g.knows_trait(&tr) {
                unresolved(cx, at, item, &tr);
            }
        }
    }
}
