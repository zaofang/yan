//! `yan semver` and the version check of `yan publish` (20.6): classify the change between two
//! versions of a package's `pub` API by the evolution table, and compare it with the declared bump.

mod api;

use std::collections::BTreeSet;
use std::path::Path;

use yan_diag::{Diagnostic, Severity, Span};

pub use self::api::symbol;
use self::api::{Auto, Field, Kind, Param, Pub, Sig, TParam, Trait};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Bump {
    None,
    Patch,
    Minor,
    Major,
}

impl Bump {
    pub fn name(self) -> &'static str {
        match self {
            Bump::None => "none",
            Bump::Patch => "patch",
            Bump::Minor => "minor",
            Bump::Major => "major",
        }
    }
}

pub struct Report {
    pub bump: Bump,
    /// Type-level breaks, one per item that forces the bump.
    pub breaks: Vec<(String, Bump, String)>,
    /// Contract changes that cannot be ordered (W014).
    pub possible: Vec<(String, String)>,
}

/// `name OP int`, the one contract shape whose strength is decidable without a solver.
fn bound(e: &str) -> Option<(String, bool, i128)> {
    let (name, op, n) = {
        let mut it = e.split_whitespace();
        (it.next()?, it.next()?, it.next()?)
    };
    let n: i128 = n.parse().ok()?;
    match op {
        ">=" => Some((name.into(), true, n)),
        ">" => Some((name.into(), true, n + 1)),
        "<=" => Some((name.into(), false, n)),
        "<" => Some((name.into(), false, n - 1)),
        _ => None,
    }
}

/// Whether `new` demands more than `old`: `Some(true)` stronger, `Some(false)` weaker or equal,
/// `None` when the two cannot be ordered.
fn stronger(old: &[String], new: &[String]) -> Option<bool> {
    if new.iter().all(|e| old.contains(e)) {
        return Some(false);
    }
    if old.iter().all(|e| new.contains(e)) {
        return Some(true);
    }
    let (o, n): (Vec<_>, Vec<_>) = (
        old.iter().map(|e| bound(e)).collect(),
        new.iter().map(|e| bound(e)).collect(),
    );
    if o.len() != 1 || n.len() != 1 {
        return None;
    }
    let ((on, olow, ov), (nn, nlow, nv)) = (o[0].clone()?, n[0].clone()?);
    if on != nn || olow != nlow {
        return None;
    }
    Some(if olow { nv > ov } else { nv < ov })
}

/// The largest bump found so far, with the first reason for it.
struct Found {
    bump: Bump,
    why: String,
}

impl Found {
    fn none() -> Self {
        Found {
            bump: Bump::None,
            why: String::new(),
        }
    }

    fn raise(&mut self, bump: Bump, why: String) {
        if bump > self.bump {
            *self = Found { bump, why };
        }
    }

    /// `more` when `new` has what `old` has not, and `less` the other way round.
    fn sets(
        &mut self,
        old: &BTreeSet<String>,
        new: &BTreeSet<String>,
        more: (Bump, String),
        less: (Bump, String),
    ) {
        if !new.is_subset(old) {
            self.raise(more.0, more.1);
        }
        if !old.is_subset(new) {
            self.raise(less.0, less.1);
        }
    }

    fn tparams(&mut self, old: &[TParam], new: &[TParam]) {
        let kinds = |ps: &[TParam]| ps.iter().map(|p| p.kind.clone()).collect::<Vec<_>>();
        if kinds(old) != kinds(new) {
            let why = yan_diag::message("semver.type_parameters_changed", &[]);
            return self.raise(Bump::Major, why);
        }
        for (o, n) in old.iter().zip(new) {
            self.sets(
                &o.bounds,
                &n.bounds,
                (Bump::Major, yan_diag::message("semver.bound_added", &[])),
                (Bump::Minor, yan_diag::message("semver.bound_removed", &[])),
            );
        }
    }

    fn auto(&mut self, old: Auto, new: Auto) {
        let each = [
            ("Send", old.send, new.send),
            ("Sync", old.sync, new.sync),
            ("Freeze", old.freeze, new.freeze),
        ];
        for (name, old, new) in each {
            if old && !new {
                let why = yan_diag::message("semver.auto_trait_lost", &[("name", name)]);
                self.raise(Bump::Major, why);
            } else if new && !old {
                let why = yan_diag::message("semver.auto_trait_gained", &[("name", name)]);
                self.raise(Bump::Minor, why);
            }
        }
    }
}

/// The change from `old` to `new` of a function that dependents call.
fn func(old: &Sig, new: &Sig, possible: &mut Vec<String>) -> Found {
    let mut out = Found::none();
    if old.what != new.what {
        out.raise(Bump::Major, yan_diag::message("semver.kind_changed", &[]));
        return out;
    }
    out.tparams(&old.tparams, &new.tparams);
    let same = |(o, n): (&Param, &Param)| o.text == n.text && (n.default || !o.default);
    let (op, np) = (&old.params, &new.params);
    if np.len() < op.len()
        || !op.iter().zip(np).all(same)
        || !np[op.len()..].iter().all(|p| p.default)
    {
        let why = yan_diag::message("semver.parameters_changed", &[]);
        out.raise(Bump::Major, why);
    } else if np.len() > op.len() || op.iter().zip(np).any(|(o, n)| o.default != n.default) {
        let why = yan_diag::message("semver.parameter_default_added", &[]);
        out.raise(Bump::Minor, why);
    }
    if old.ret != new.ret || old.from != new.from {
        out.raise(Bump::Major, yan_diag::message("semver.return_changed", &[]));
    }
    if new.is_unsafe != old.is_unsafe {
        out.raise(
            if new.is_unsafe {
                Bump::Major
            } else {
                Bump::Minor
            },
            yan_diag::message("semver.unsafe_changed", &[]),
        );
    }
    if new.unordered != old.unordered {
        out.raise(
            if new.unordered {
                Bump::Major
            } else {
                Bump::Minor
            },
            yan_diag::message("semver.unordered_changed", &[]),
        );
    }
    out.sets(
        &old.fail,
        &new.fail,
        (Bump::Major, yan_diag::message("semver.fail_grew", &[])),
        (Bump::Minor, yan_diag::message("semver.fail_shrank", &[])),
    );
    out.sets(
        &old.caps,
        &new.caps,
        (
            Bump::Major,
            yan_diag::message("semver.capability_added", &[]),
        ),
        (
            Bump::Minor,
            yan_diag::message("semver.capability_removed", &[]),
        ),
    );
    match stronger(&old.pre, &new.pre) {
        Some(true) => out.raise(
            Bump::Major,
            yan_diag::message("semver.pre_strengthened", &[]),
        ),
        Some(false) if old.pre != new.pre => {
            out.raise(Bump::Minor, yan_diag::message("semver.pre_weakened", &[]));
        }
        None => possible.push(yan_diag::message("W014.pre_changed", &[])),
        Some(false) => {}
    }
    // `post` is the dual: a stronger post only helps callers.
    match stronger(&old.post, &new.post) {
        Some(true) => out.raise(
            Bump::Minor,
            yan_diag::message("semver.post_strengthened", &[]),
        ),
        Some(false) if old.post != new.post => {
            out.raise(Bump::Major, yan_diag::message("semver.post_weakened", &[]));
        }
        None => possible.push(yan_diag::message("W014.post_changed", &[])),
        Some(false) => {}
    }
    if !old.ex.iter().all(|e| new.ex.contains(e)) {
        out.raise(Bump::Major, yan_diag::message("semver.ex_changed", &[]));
    } else if new.ex.len() > old.ex.len() {
        out.raise(Bump::Minor, yan_diag::message("semver.ex_added", &[]));
    }
    out
}

/// The change of a trait, which dependents both call and implement: what eases one side of a
/// method's contract with them tightens the other.
fn trait_(old: &Trait, new: &Trait, possible: &mut Vec<String>) -> Found {
    let mut out = Found::none();
    out.tparams(&old.tparams, &new.tparams);
    if (old.is_unsafe, &old.supers, &old.assoc) != (new.is_unsafe, &new.supers, &new.assoc) {
        let why = yan_diag::message("semver.trait_header_changed", &[]);
        out.raise(Bump::Major, why);
    }
    let said = |key: &str, name: &str| format!("{}: `{name}`", yan_diag::message(key, &[]));
    for (name, (n, default)) in &new.methods {
        let Some((o, had)) = old.methods.get(name) else {
            let (bump, why) = match default {
                true => (Bump::Minor, said("semver.trait_default_added", name)),
                false => (Bump::Major, said("semver.trait_method_added", name)),
            };
            out.raise(bump, why);
            continue;
        };
        let found = func(o, n, possible);
        let only_ex = o.ex != n.ex && found.bump == Bump::Minor;
        if found.bump > Bump::None && !only_ex {
            out.raise(Bump::Major, said("semver.trait_signature_changed", name));
        } else {
            out.raise(found.bump, found.why);
        }
        match (had, default) {
            (true, false) => out.raise(Bump::Major, said("semver.trait_default_removed", name)),
            (false, true) => out.raise(Bump::Minor, said("semver.trait_default_added", name)),
            _ => {}
        }
    }
    if old.methods.keys().any(|k| !new.methods.contains_key(k)) {
        let why = yan_diag::message("semver.trait_method_removed", &[]);
        out.raise(Bump::Major, why);
    }
    out
}

fn item(old: &Pub, new: &Pub, possible: &mut Vec<String>) -> Found {
    let grow = if new.non_exhaustive {
        Bump::Minor
    } else {
        Bump::Major
    };
    let mut out = Found::none();
    match (&old.kind, &new.kind) {
        (Kind::Fn(a), Kind::Fn(b)) => out = func(a, b, possible),
        (
            Kind::Record {
                tparams: ps,
                fields: a,
                auto: x,
            },
            Kind::Record {
                tparams: qs,
                fields: b,
                auto: y,
            },
        ) => {
            out.tparams(ps, qs);
            out.auto(*x, *y);
            // A field that is not `pub` is outside the exported API (RFC 0103 D1.5).
            let public = |fs: &[Field]| -> Vec<String> {
                fs.iter()
                    .filter(|f| f.public)
                    .map(|f| f.text.clone())
                    .collect()
            };
            // A literal names every field (R1160), so the first hidden field takes the literal
            // away from dependents.
            let hidden = |fs: &[Field]| fs.iter().any(|f| !f.public);
            if !hidden(a) && hidden(b) {
                let why = yan_diag::message("semver.record_hidden_field", &[]);
                out.raise(Bump::Major, why);
            }
            if !public(b).starts_with(&public(a)) {
                let why = yan_diag::message("semver.record_fields_changed", &[]);
                out.raise(Bump::Major, why);
            } else if public(b).len() > public(a).len() {
                out.raise(grow, yan_diag::message("semver.record_field_added", &[]));
            }
            // Data that the old version wrote has no such field.
            let added = |f: &&Field| !a.iter().any(|o| o.text == f.text);
            if old.wire && new.wire && b.iter().filter(added).any(|f| !f.absent) {
                let why = yan_diag::message("semver.wire_field_added", &[]);
                out.raise(Bump::Major, why);
            }
        }
        (
            Kind::Sum {
                tparams: ps,
                variants: a,
                auto: x,
            },
            Kind::Sum {
                tparams: qs,
                variants: b,
                auto: y,
            },
        ) => {
            out.tparams(ps, qs);
            out.auto(*x, *y);
            if !b.starts_with(a) {
                let why = yan_diag::message("semver.variants_changed", &[]);
                out.raise(Bump::Major, why);
            } else if b.len() > a.len() {
                out.raise(grow, yan_diag::message("semver.variant_added", &[]));
            }
        }
        (Kind::Trait(a), Kind::Trait(b)) => out = trait_(a, b, possible),
        (
            Kind::Other {
                what: a,
                text: s,
                auto: x,
            },
            Kind::Other {
                what: b,
                text: t,
                auto: y,
            },
        ) if a == b => {
            out.auto(*x, *y);
            if s != t {
                let what = if *a == "constant" {
                    "semver.const_changed"
                } else {
                    "semver.type_changed"
                };
                out.raise(Bump::Major, yan_diag::message(what, &[]));
            }
        }
        _ => out.raise(Bump::Major, yan_diag::message("semver.kind_changed", &[])),
    }
    if new.non_exhaustive != old.non_exhaustive {
        out.raise(
            if new.non_exhaustive {
                Bump::Major
            } else {
                Bump::Minor
            },
            yan_diag::message("semver.non_exhaustive_changed", &[]),
        );
    }
    if new.layout != old.layout {
        // A type that gains C's layout or its fields' order keeps all that dependents could do.
        let free = old.layout.is_none() && matches!(new.layout.as_deref(), Some("c" | "ordered"));
        out.raise(
            if free { Bump::Minor } else { Bump::Major },
            yan_diag::message("semver.layout_changed", &[]),
        );
    }
    if new.deprecated && !old.deprecated {
        out.raise(Bump::Minor, yan_diag::message("semver.deprecated", &[]));
    }
    if old.preview {
        // Outside the compatibility promise (20.6).
        out.bump = out.bump.min(Bump::Minor);
    }
    out
}

/// Compares the packages at `base` and `new`; each is a package directory or a bare directory of
/// modules.
pub fn compare(base: &Path, new: &Path) -> Result<Report, String> {
    let read = |root: &Path| api::read(root).map_err(|e| format!("{}: {e}", root.display()));
    let (old, cur) = (read(base)?, read(new)?);
    let mut report = Report {
        bump: Bump::None,
        breaks: Vec::new(),
        possible: Vec::new(),
    };
    let mut note = |name: &str, bump: Bump, why: String| {
        if bump >= Bump::Major {
            report.breaks.push((name.to_owned(), bump, why));
        }
        report.bump = report.bump.max(bump);
    };
    let mut possible = Vec::new();
    for (name, o) in &old.items {
        // An item that moved is still there under its old name when that is an alias of it.
        let Some(n) = cur.find(name) else {
            let bump = if o.preview { Bump::Minor } else { Bump::Major };
            note(name, bump, yan_diag::message("semver.removed", &[]));
            continue;
        };
        let mut unsure = Vec::new();
        let found = item(o, n, &mut unsure);
        possible.extend(unsure.into_iter().map(|p| (name.clone(), p)));
        note(name, found.bump, found.why);
    }
    for name in old.aliases.keys().filter(|a| !cur.has(a)) {
        note(name, Bump::Major, yan_diag::message("semver.removed", &[]));
    }
    for (name, to) in &old.aliases {
        if cur.aliases.get(name).is_some_and(|t| t != to) {
            note(
                name,
                Bump::Major,
                yan_diag::message("semver.alias_changed", &[]),
            );
        }
    }
    for (name, bounds) in &old.impls {
        match cur.impls.get(name) {
            None => note(
                name,
                Bump::Major,
                yan_diag::message("semver.impl_removed", &[]),
            ),
            Some(now) => {
                if let (Some(o), Some(n)) = (bounds, now)
                    && !n.is_subset(o)
                {
                    note(
                        name,
                        Bump::Major,
                        yan_diag::message("semver.bound_added", &[]),
                    );
                }
            }
        }
    }
    for (symbol, sig) in &old.exports {
        match cur.exports.get(symbol) {
            None => note(
                symbol,
                Bump::Major,
                yan_diag::message("semver.export_removed", &[]),
            ),
            Some(s) if s != sig => {
                note(
                    symbol,
                    Bump::Major,
                    yan_diag::message("semver.export_changed", &[]),
                );
            }
            _ => {}
        }
    }
    for (name, major) in &old.dependencies {
        if cur.dependencies.get(name).is_some_and(|m| m != major) {
            note(
                name,
                Bump::Major,
                yan_diag::message("semver.dependency_major", &[]),
            );
        }
    }
    let more = [
        cur.items
            .keys()
            .chain(cur.aliases.keys())
            .find(|k| !old.has(k)),
        cur.impls.keys().find(|k| !old.impls.contains_key(*k)),
        cur.exports.keys().find(|k| !old.exports.contains_key(*k)),
    ];
    for name in more.into_iter().flatten() {
        note(name, Bump::Minor, yan_diag::message("semver.added", &[]));
    }
    // Public items are the only ones compared; a private-only change is still a patch.
    if report.bump == Bump::None && old.sources != cur.sources {
        report.bump = Bump::Patch;
    }
    report.possible = possible;
    Ok(report)
}

fn version(root: &Path) -> Result<String, String> {
    let path = root.join("package.yag");
    let src = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let (m, _) = yan_yag::parse("package.yag", &src, false);
    m.and_then(|m| yan_elab::manifest(&m))
        .and_then(|m| m.version)
        .ok_or_else(|| format!("{}: no `version`", path.display()))
}

fn parts(v: &str) -> Option<[u64; 3]> {
    let mut it = v.split(['-', '+']).next()?.split('.');
    let mut next = || it.next().and_then(|p| p.parse().ok());
    Some([next()?, next()?, next()?])
}

/// The bump from `base` to `new`; in 0.y.z, y is the major (19.1).
pub fn declared(base: &str, new: &str) -> Result<Bump, String> {
    let (b, n) = parts(base).zip(parts(new)).ok_or_else(|| {
        yan_diag::message("semver.not_a_version", &[("base", base), ("new", new)])
    })?;
    let lead = usize::from(b[0] == 0 && n[0] == 0);
    Ok(match (0..3).find(|&i| b[i] != n[i]) {
        Some(i) if i <= lead => Bump::Major,
        Some(i) if i == lead + 1 => Bump::Minor,
        Some(_) => Bump::Patch,
        None => Bump::None,
    })
}

/// The diagnostics of a package at `root` against the published `base`: `code` for a declared
/// bump below the minimum (E013 for `yan semver`, E008 for `yan publish`), W014 for contract
/// changes that cannot be ordered.
pub fn findings(root: &Path, base: &Path, code: &str) -> Result<Vec<Diagnostic>, String> {
    let report = compare(base, root)?;
    let have = declared(&version(base)?, &version(root)?)?;
    let mut out = Vec::new();
    if have < report.bump {
        let detail = report
            .breaks
            .iter()
            .map(|(item, _, why)| format!("{item}: {why}"))
            .collect::<Vec<_>>()
            .join("; ");
        out.push(Diagnostic::error(
            code,
            "package.yag",
            Span::default(),
            "",
            yan_diag::message(
                code,
                &[
                    ("have", have.name()),
                    ("minimum", report.bump.name()),
                    ("detail", &detail),
                ],
            ),
        ));
    }
    for (item, what) in report.possible {
        let mut d = Diagnostic::error("W014", "package.yag", Span::default(), "", what);
        d.severity = Severity::Warning;
        out.push(d.with_item(item));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn declared_bump_by_version() {
        assert_eq!(declared("1.2.0", "2.0.0"), Ok(Bump::Major));
        assert_eq!(declared("1.2.0", "1.3.0"), Ok(Bump::Minor));
        assert_eq!(declared("1.2.0", "1.2.1"), Ok(Bump::Patch));
        assert_eq!(declared("0.4.0", "0.5.0"), Ok(Bump::Major));
        assert_eq!(declared("0.4.0", "0.4.1"), Ok(Bump::Minor));
    }

    #[test]
    fn bounds_order_contracts() {
        let one = |s: &str| vec![s.to_owned()];
        assert_eq!(stronger(&one("x >= 0"), &one("x >= 1")), Some(true));
        assert_eq!(stronger(&one("x >= 1"), &one("x >= 0")), Some(false));
        assert_eq!(stronger(&one("x >= 1"), &one("y != 0")), None);
        assert_eq!(stronger(&[], &one("y != 0")), Some(true));
        assert_eq!(stronger(&one("y != 0"), &[]), Some(false));
    }
}
