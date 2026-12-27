//! Failure inference (15.3): the elaborator infers the `fail` a non-`pub` Yan function omits,
//! per strongly connected component, from what its body raises where the failure passes up
//! (#2698 D3, #2699, #2730). The facts are elaboration's own: a function is lowered as one without
//! `fail`, and each failure it would report there (E310) is counted instead. So R1173 (a call
//! handled at the call), R1199 (a handled direct call), R1335 (a lazy std adapter holds the
//! closure) and the sources a failing closure passes through (`yan_core::failing::sources`: a
//! copy, a `var`, a join point) decide inference as they decide checking, with no second copy.
//!
//! Counted, as before (#2698): `fail`, `?` on a call of a module function or of a failing
//! closure the function writes, a cancel scope (R472), and a failing closure whose failure
//! passes up (its R1200 failure). Not counted yet: `?` on a std, capability or method call, or
//! on a `Result` value; such a raise stays E310 (#2729).

use super::*;
use crate::rollback::Pass;

/// The function whose `fail` is being inferred, and what its body raises where the failure
/// passes up.
pub(crate) struct Inferring {
    pub item: String,
    pub raised: Vec<Ty>,
    /// The raise being lowered is one inference does not count.
    pub skip: bool,
}

/// Infers the `fail` of each function of `m` marked [`j::FuncDef::infer_fail`] and writes it
/// into its signature in `g`, before any body is lowered for the module. Each round lowers every
/// such function once with the others' current failures; a `?` on one whose failure is not known
/// yet raises nothing. Failures only grow, so the rounds reach the least fixed point: a strongly
/// connected component fails with what its members raise outside it.
pub(crate) fn run(g: &mut Globals, m: &j::Module, cx: &mut Cx) {
    let fns: Vec<(&j::Item, &j::FuncDef)> = m
        .items
        .iter()
        .filter_map(|it| match &it.kind {
            j::ItemKind::Func(f)
                if f.infer_fail
                    && !g.templates.contains_key(&f.name)
                    && !kernel::is_kernel(it)
                    && kernel::launched(&f.name).is_none()
                    && g.fns.contains_key(&f.name) =>
            {
                Some((it, f))
            }
            _ => None,
        })
        .collect();
    if fns.is_empty() {
        return;
    }
    for (_, f) in &fns {
        if let Some(s) = g.fns.get_mut(&f.name) {
            s.fail = None;
        }
    }
    let own = cx.module_options();
    // Each round adds a member to some failure or ends; the members are finitely many.
    loop {
        let mut changed = false;
        for (it, f) in &fns {
            let fail = raised(g, it, f, own, cx);
            let s = g
                .fns
                .get_mut(&f.name)
                .expect("an inferred function has a signature");
            if s.fail != fail {
                s.fail = fail;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    cx.set_module_options(own);
}

/// What `f`'s body raises where the failure passes up, lowered as a function without `fail`
/// against the failures `g` holds now: the members, sorted by name as the inlay hint and `yan
/// view` print them. The lowering leaves nothing behind: its diagnostics, marks and generated
/// instances belong to the real lowering, which follows with the inferred `fail`.
fn raised(
    g: &Globals,
    it: &j::Item,
    f: &j::FuncDef,
    own: crate::ModuleOptions,
    cx: &mut Cx,
) -> Option<Ty> {
    let mut sig = g.fns[&f.name].clone();
    sig.fail = None;
    let saved = Pass::take(g, cx);
    cx.set_module_options(cx.links.item_options(it, own));
    cx.ffi |= f.unsafe_at.is_some();
    cx.inferring = Some(Inferring {
        item: f.name.clone(),
        raised: Vec::new(),
        skip: false,
    });
    // An item that does not lower is reported by the real lowering; what it raised up to there
    // still counts.
    let _ = lower::function(g, f, &sig, it.vis.is_pub(), cx);
    let found = cx.inferring.take().map(|i| i.raised).unwrap_or_default();
    saved.restore(g, cx);
    let mut members: Vec<Ty> = Vec::new();
    for e in found {
        let ms = match e {
            Ty::Union(ms) => ms,
            e => vec![e],
        };
        for m in ms {
            if m != Ty::Err && !members.contains(&m) {
                members.push(m);
            }
        }
    }
    members.sort_by_key(|m| m.to_string());
    match members.len() {
        0 => None,
        1 => members.pop(),
        _ => Some(Ty::Union(members)),
    }
}
