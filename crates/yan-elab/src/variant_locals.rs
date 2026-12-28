//! A local spelled like a variant (#4492). The surfaces tell a binder from a variant by the type
//! it meets, so `Ready = q` and `case Some(Ready):` bind a local `Ready` beside `type State =
//! Ready() | Idle()`. Yan Core reads a bare name in a pattern that names a variant as that
//! variant (R1558), so elaboration gives each such binder a name no variant has, with each use
//! of it in its scope. Locals are named by binding order in the hashed text (R519), so the new
//! name is no part of an item's hash; the written name stays in the item's name table, from which
//! raise restores it (R559) and the checker's diagnostics take it (`yan_db`).

use std::collections::{HashMap, HashSet};

use yan_core::ast as y;
use yan_core::bindings;
use yan_core::hash;

/// The written name of each local of each item of `m` that this renamed, by its new name, in
/// item order. No two items share a new name.
pub(crate) fn rename(m: &mut y::Module) -> Vec<HashMap<y::Name, y::Name>> {
    let variants = variant_names(m);
    let mut out = vec![HashMap::new(); m.items.len()];
    let mut taken = item_names(m);
    taken.extend(variants.iter().cloned());
    let mut units = None;
    for (k, written) in out.iter_mut().enumerate() {
        let plans = plan(m, &m.items[k], &variants, &taken, written);
        if plans.is_empty() {
            continue;
        }
        // A new name is the module's only local of that name, so it reads back one way.
        taken.extend(written.keys().cloned());
        let units: &HashSet<y::Name> =
            units.get_or_insert_with(|| yan_check::own::ctors(&m.items).units().clone());
        for (f, renames) in bodies_mut(&mut m.items[k]).into_iter().zip(plans) {
            if let (params, Some(body)) = f
                && !renames.is_empty()
            {
                hash::rename_binders(params, body, &renames, units);
            }
        }
    }
    out
}

/// For each body of `it`, in [`bodies_mut`] order, the binders spelled like one of `variants` and
/// their new names, empty when none is; `written` gains each new name's written one. Empty when
/// no body binds such a name.
fn plan(
    m: &y::Module,
    it: &y::Item,
    variants: &HashSet<y::Name>,
    taken: &HashSet<y::Name>,
    written: &mut HashMap<y::Name, y::Name>,
) -> Vec<HashMap<*const y::Name, y::Name>> {
    let found: Vec<Vec<(*const y::Name, y::Name)>> = bodies(it)
        .into_iter()
        .map(|(params, body)| body.map_or_else(Vec::new, |b| bindings::binders(m, params, b)))
        .collect();
    if !found.iter().flatten().any(|(_, n)| variants.contains(n)) {
        return Vec::new();
    }
    // A new name hides no other local of the item, nor an item, variant or parameter.
    let mut taken = taken.clone();
    taken.extend(found.iter().flatten().map(|(_, n)| n.clone()));
    for (params, _) in bodies(it) {
        taken.extend(params.iter().map(|p| match p {
            y::Param::Value { name, .. } | y::Param::Cap { name, .. } => name.clone(),
        }));
    }
    let mut new: HashMap<y::Name, y::Name> = HashMap::new();
    found
        .into_iter()
        .map(|bs| {
            bs.into_iter()
                .filter(|(_, n)| variants.contains(n))
                .map(|(at, n)| {
                    let to = new.entry(n.clone()).or_insert_with(|| {
                        let to = fresh(&n, &taken);
                        taken.insert(to.clone());
                        written.insert(to.clone(), n.clone());
                        to
                    });
                    (at, to.clone())
                })
                .collect()
        })
        .collect()
}

/// `_n`, or `_n_2`, `_n_3` and on when that is taken. It starts with no capital, so raise does
/// not read it as a variant, and the `_` before a number keeps it out of the form of
/// elaboration's temporaries, `_t1`, which raise folds away.
fn fresh(n: &str, taken: &HashSet<y::Name>) -> y::Name {
    let base = format!("_{n}");
    (1..)
        .map(|k| match k {
            1 => base.clone(),
            k => format!("{base}_{k}"),
        })
        .find(|c| !taken.contains(c))
        .expect("an unbounded range has a free name")
}

/// The names Yan Core reads as a variant in a pattern: each variant of a sum `m` declares,
/// with or without fields, and the prelude's `None`.
fn variant_names(m: &y::Module) -> HashSet<y::Name> {
    let mut out: HashSet<y::Name> = (m.items.iter())
        .filter_map(|it| match &it.kind {
            y::ItemKind::Sum(s) => Some(s.variants.iter().map(|v| v.name.clone())),
            _ => None,
        })
        .flatten()
        .collect();
    out.insert("None".into());
    out
}

/// The last segment of the path of each item of `m`, which a body may name.
fn item_names(m: &y::Module) -> HashSet<y::Name> {
    let path = |it: &y::Item| -> Option<y::Name> {
        let p = match &it.kind {
            y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => &f.path,
            y::ItemKind::Inst(i) => &i.def.path,
            y::ItemKind::Record(r) => &r.path,
            y::ItemKind::Sum(s) => &s.path,
            y::ItemKind::Newtype(n) => &n.path,
            y::ItemKind::Trait(t) => &t.path,
            y::ItemKind::Const(c) => &c.path,
            y::ItemKind::Lazy(l) => &l.path,
            _ => return None,
        };
        p.last().cloned()
    };
    m.items.iter().filter_map(path).collect()
}

type Body<'a> = (&'a [y::Param], Option<&'a y::Block>);
type BodyMut<'a> = (&'a [y::Param], Option<&'a mut y::Block>);

/// The bodies of `it` with the parameters each sees: a function's, generator's or instance's, an
/// `impl`'s functions' and a test's.
fn bodies(it: &y::Item) -> Vec<Body<'_>> {
    match &it.kind {
        y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => vec![(&f.params, f.body.as_ref())],
        y::ItemKind::Inst(i) => vec![(&i.def.params, i.def.body.as_ref())],
        y::ItemKind::Impl(i) => (i.fns.iter())
            .map(|f| (f.params.as_slice(), f.body.as_ref()))
            .collect(),
        y::ItemKind::Test(t) => vec![(&[], Some(&t.body))],
        _ => Vec::new(),
    }
}

/// [`bodies`], to change.
fn bodies_mut(it: &mut y::Item) -> Vec<BodyMut<'_>> {
    match &mut it.kind {
        y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => vec![(&f.params, f.body.as_mut())],
        y::ItemKind::Inst(i) => vec![(&i.def.params, i.def.body.as_mut())],
        y::ItemKind::Impl(i) => (i.fns.iter_mut())
            .map(|f| (f.params.as_slice(), f.body.as_mut()))
            .collect(),
        y::ItemKind::Test(t) => vec![(&[], Some(&mut t.body))],
        _ => Vec::new(),
    }
}
