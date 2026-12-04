//! The traits of the std sources as a module sees them (10.2, #2668): `Sched`, `Log`, `Io` and
//! the rest are declared once, in the std sources, and a module that names one gets the
//! signatures of its methods from that declaration, elaborated as a module trait's are. A value
//! of a type parameter bounded by one calls those methods (R1246), and a written impl of one is
//! checked against them (R1216, in [`crate::impls`]). The module's Yan Core declares each,
//! marked `@std` ([`declarations`]), so yan-check types such a call as it types one through a
//! module trait (#2779, decision #2780).

use yan_core::ast as y;
use yan_diag::{Diagnostic, Span};
use yan_hir as j;

use crate::ty::Ty;
use crate::{Globals, Sig, sig, stdlib};

impl Globals {
    /// The methods of trait `tr`, with `Self` as a type parameter: the module's own trait, or a
    /// trait of the std sources the module names.
    pub(crate) fn trait_sigs(&self, tr: &str) -> Option<&Vec<(String, Sig)>> {
        self.traits.get(tr).or_else(|| self.std_traits.get(tr))
    }
}

/// The method signatures of each std trait `m` names and does not declare. A signature beyond
/// what the elaborator supports is left out, so a call of that method through a bound stays E017
/// (`lower::method`) instead of being typed from a guess.
pub(crate) fn collect(g: &mut Globals, m: &j::Module) {
    let words = stdlib::raw_words(m);
    let mut named: Vec<&str> = words
        .iter()
        .map(String::as_str)
        .filter(|w| !g.trait_params.contains_key(*w) && stdlib::std_trait(w).is_some())
        .collect();
    named.sort_unstable();
    for name in named {
        let Some((module, t)) = stdlib::std_trait(name) else {
            continue;
        };
        let mut cx = stdlib::std_cx(module);
        let outer = std::mem::replace(&mut *g.scope.borrow_mut(), vec!["Self".into()]);
        let ms = t
            .sigs
            .iter()
            .filter_map(|(_, f)| Some((f.name.clone(), sig(g, f, &mut cx).ok()?)))
            .collect();
        *g.scope.borrow_mut() = outer;
        g.std_traits.insert(name.to_owned(), ms);
    }
}

/// Whether std trait `tr` declares a method `m` and the module cannot declare `tr`, because a
/// method of it has no signature here (R1351), or `tr` is a std trait with no declaration to
/// read one from (`Drop`, `Index`): a call of `m` through a bound on it is then E017, not an
/// unresolved name. A call of a method that has a signature is E017 as well when another has
/// none: the module's Yan Core cannot declare the trait the call is checked against (#2782
/// item 4).
pub(crate) fn unsigned(g: &Globals, tr: &str, m: &str) -> bool {
    match stdlib::std_trait(tr) {
        Some((_, t)) => t.sigs.iter().any(|(_, f)| f.name == m) && unsigned_method(g, tr).is_some(),
        None => crate::bound_names::std_impl(tr),
    }
}

/// The Yan Core declaration of std trait `tr` as module `g` sees it (R1216, R1246): its methods
/// with the signatures [`collect`] gave them, lowered as a module trait's are, its supertraits and
/// associated types, marked `@std` (#2770 item 4, #2773 item 1). The one form of a std trait's
/// signatures outside the elaborator: the module declares it (`declarations`), so the Yan Core
/// checker types a call through a bound on it, and `dyn_target` decides object safety on it.
/// None when `tr` is no std trait, or declares a method the module has no signature for.
pub(crate) fn declaration(g: &Globals, tr: &str) -> Option<y::Trait> {
    let (_, t) = stdlib::std_trait(tr)?;
    if unsigned_method(g, tr).is_some() {
        return None;
    }
    let ms = g.std_traits.get(tr).map_or(&[][..], Vec::as_slice);
    let supers = (t.supers.iter())
        .filter_map(|b| match b {
            j::Bound::Path { path, .. } => Some(y::Named {
                path: path.clone(),
                args: Vec::new(),
            }),
            j::Bound::Nat => None,
        })
        .collect();
    Some(y::Trait {
        is_unsafe: t.unsafe_,
        vis: y::Vis::Pub,
        path: vec![tr.to_owned()],
        tparams: Vec::new(),
        supers,
        assoc: t.assoc.clone(),
        sigs: (ms.iter())
            .map(|(m, s)| crate::lower::signature::signature(m, s, false, Span::default()))
            .collect(),
        derived: None,
    })
}

/// The first method std trait `tr` declares that the module has no signature for.
fn unsigned_method(g: &Globals, tr: &str) -> Option<&'static str> {
    let (_, t) = stdlib::std_trait(tr)?;
    let ms = g.std_traits.get(tr).map_or(&[][..], Vec::as_slice);
    (t.sigs.iter())
        .map(|(_, f)| f.name.as_str())
        .find(|f| ms.iter().all(|(m, _)| m != f))
}

/// The items declaring each std trait the module names (`collect`), in name order, each marked
/// `@std` (the mark yan-check's `std_bound_call` reads): the module's Yan Core carries the
/// signatures its calls through a bound on a std trait are checked against, as it carries a
/// sibling module's trait (R1225) and a std record it names. A trait with a method the module
/// has no signature for is left out: a call of that method is E017 already (`unsigned`).
pub(crate) fn declarations(g: &Globals) -> Vec<y::Item> {
    let mut names: Vec<&String> = g.std_traits.keys().collect();
    names.sort_unstable();
    names
        .into_iter()
        .filter_map(|n| declaration(g, n))
        .map(|t| y::Item {
            attrs: vec![y::Attr {
                name: yan_core::trait_call::STD_MARK.to_owned(),
                args: None,
            }],
            kind: y::ItemKind::Trait(t),
            span: Span {
                line: 1,
                col: 1,
                end_line: 1,
                end_col: 1,
            },
        })
        .collect()
}

/// The `@std` declaration of std trait `tr` that a module naming `tr` and nothing else gets
/// ([`declarations`]): what R1351 says a `@std` declaration of `tr` is. None when `tr` is no
/// std trait, or one the module cannot declare.
fn std_declaration(tr: &str) -> Option<y::Item> {
    stdlib::std_trait(tr)?;
    let src = format!("def f[T: {tr}](t: T) -> int:\n    return 0\n");
    let (h, _) = yan_yag::parse("std.yag", &src, false);
    let (m, _) = crate::elaborate("std.yag", &src, &h?, crate::Options::default()).ok()?;
    (m.items.into_iter()).find(|it| {
        matches!(&it.kind, y::ItemKind::Trait(t) if t.path == [tr])
            && yan_core::trait_call::is_std_declaration(it)
    })
}

/// E146 for each `@std` declaration of `m`, a module of hand-written Yan Core, that is not the
/// std sources' declaration of its trait (R1351, #2782 item 2): the first line of it, as Yan
/// Core prints it, that differs from that declaration's. The elaborator writes the declarations
/// of a module it elaborates ([`declarations`]); `yan_check` checks the mark's name and place.
pub fn check_declarations(file: &str, m: &y::Module) -> Vec<Diagnostic> {
    let text = |it: &y::Item| -> Vec<String> {
        let one = y::Module {
            header: Vec::new(),
            path: vec!["m".into()],
            items: vec![it.clone()],
        };
        (yan_core::print(&one).lines())
            .skip(1)
            .map(str::trim)
            .filter(|l| !l.is_empty() && *l != "}")
            .map(str::to_owned)
            .collect()
    };
    let mut out = Vec::new();
    for it in &m.items {
        let y::ItemKind::Trait(t) = &it.kind else {
            continue;
        };
        if !yan_core::trait_call::is_std_declaration(it) {
            continue;
        }
        let tr = t.path.join(".");
        let msg = match std_declaration(&tr) {
            None => yan_diag::message("E146.std_undeclarable", &[("tr", &tr)]),
            Some(want) => {
                let (got, want) = (text(it), text(&want));
                let Some(k) = (0..got.len().max(want.len())).find(|&k| got.get(k) != want.get(k))
                else {
                    continue;
                };
                match (got.get(k), want.get(k)) {
                    (Some(g), Some(w)) => yan_diag::message(
                        "E146.std_differs",
                        &[("tr", &tr), ("got", g), ("want", w)],
                    ),
                    (None, Some(w)) => {
                        yan_diag::message("E146.std_lacks", &[("tr", &tr), ("want", w)])
                    }
                    (Some(g), None) => {
                        yan_diag::message("E146.std_adds", &[("tr", &tr), ("got", g)])
                    }
                    (None, None) => continue,
                }
            }
        };
        let at = Span {
            end_line: it.span.line,
            end_col: it.span.col,
            ..it.span
        };
        let item = format!("{}.{tr}", m.path.join("."));
        out.push(Diagnostic::error(yan_core::attrs::CODE, file, at, "", msg).with_item(&item));
    }
    out
}

/// Why a value of type `xt` cannot be boxed as `dyn tr`, `tr` a trait of the std sources
/// (#2691 item 6): E333 when the trait is not object-safe, by the one rule a module trait's
/// `dyn` is checked by (R1005, `yan_core::object_safety`); E017 when a method of the trait has no
/// signature here, so object safety cannot be decided, or when `xt` is a std capability's
/// handler type, whose operations a call on the `dyn` value does not reach yet (#2691 item 1).
pub(crate) fn dyn_target(g: &Globals, xt: &Ty, tr: &str) -> Option<(&'static str, String)> {
    // The trait and its supertraits, each in its Yan Core form.
    let mut core: Vec<y::Trait> = Vec::new();
    let mut todo = vec![tr.to_owned()];
    while let Some(n) = todo.pop() {
        if core.iter().any(|c| c.path == [n.as_str()]) || stdlib::std_trait(&n).is_none() {
            continue;
        }
        let Some(t) = declaration(g, &n) else {
            let m = unsigned_method(g, &n).unwrap_or_default();
            let msg = yan_diag::message("E017.std_trait_dyn_unsigned", &[("tr", tr), ("m", m)]);
            return Some(("E017", msg));
        };
        todo.extend(t.supers.iter().map(|b| b.path.join(".")));
        core.push(t);
    }
    let get = |n: &str| core.iter().find(|c| c.path == [n]);
    if let Some(why) = yan_core::object_safety::violation(get(tr)?, &get) {
        let text = format!("dyn {tr}");
        let msg = yan_diag::message("E333.object_safe", &[("type_text", &text), ("why", &why)]);
        return Some(("E333", msg));
    }
    match xt {
        Ty::Data(n) if yan_std::registry::is_capability(n) => Some((
            "E017",
            yan_diag::message("E017.std_handler_dyn", &[("ty", n), ("tr", tr)]),
        )),
        _ => None,
    }
}
