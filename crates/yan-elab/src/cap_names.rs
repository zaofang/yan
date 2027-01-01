//! Which declaration a capability name means (7.1, #4663, #4678). A `uses` entry, a member of a
//! capability set (R431) and a name in a callable type's `uses` (R1555) name a capability by its
//! binding (`http_client`) or its trait (`HttpClient`, `uses Kv as cache`), and the name means
//! the first of these that has it:
//!
//! 1. a built-in capability (7.1, [`yan_core::sharing::BUILT_IN`]);
//! 2. a `@capability` trait the linked module holds: its own, or one the linker copied from the
//!    module or package that declares it (`package::cap_traits`);
//! 3. a foreign library's capability (12.2): an extern block of the module, or one the linker
//!    resolved in the packages of the uses' homes ([`crate::package::Linked::cap_libraries`]),
//!    where R1064 hides a dependency's ffi modules.
//!
//! A name that means none of these is E200 at the entry: nothing declares it, so no handler can
//! be bound for it (`with` of it is E201) and no sharing class (R342) is known for it. A plain
//! trait is not a capability, so an entry that names one is E200 too, with that said.
//!
//! Yan Core tells capabilities apart by their trait's name alone, so a capability named like a
//! built-in would be std's in every module but its own (#4663): a `@capability` trait whose name
//! is a built-in's interface or binds a built-in's name is E346 at the trait, as a library named
//! like one is E913 (R1059), and an entry that names a built-in in a module whose own trait has
//! its interface's name is E346 at the entry. Hand-written Yan Core has no `@capability` mark, so
//! there a trait of the module that a `cap` names is the capability ([`check_yir`]).

use std::collections::{BTreeMap, HashMap, HashSet};

use yan_core::ast as y;
use yan_core::facts::{capability_binding, capability_type, uses_trait};
use yan_core::sharing::{BUILT_IN, built_in_type};
use yan_diag::{Diagnostic, Span};
use yan_hir as j;

use crate::Cx;

/// The code of a declaration that takes a built-in capability's name.
pub(crate) const HIDES: &str = "E346";

/// What a capability name means in a module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Means {
    /// A built-in capability.
    BuiltIn,
    /// A `@capability` trait the linked module holds.
    User,
    /// A foreign library's capability.
    Library,
    /// A built-in capability whose interface's name a trait of the module also has, so Yan
    /// Core would read the entry as the trait: the trait's name.
    Hidden(String),
    /// A trait that is not marked `@capability`: its name.
    PlainTrait(String),
    /// No capability.
    Nothing,
}

/// The capability declarations a module can name.
#[derive(Clone, Debug, Default)]
pub(crate) struct Scope {
    /// The traits the linked module holds, own and copied, std's left out, by their own name: a
    /// copy is named by its module's path and its own name (`counting.Counter`), and so is every
    /// item of a unit (RFC 0187 D3).
    traits: HashMap<String, Declared>,
    /// The capability traits of foreign libraries: of the module's extern blocks and those the
    /// linker resolved.
    libraries: HashSet<String>,
}

/// The traits of one own name.
#[derive(Clone, Debug, Default)]
struct Declared {
    /// Whether one of them is marked `@capability`.
    capability: bool,
    /// The modules, by the path their items' names start with, that declare a plain one.
    plain_in: HashSet<String>,
}

/// The module path that `name`, an item of a linked module, starts with: empty for the module's
/// own, `counting` for a copy `counting.Counter`.
fn home(name: &str) -> &str {
    name.rsplit_once('.').map_or("", |(m, _)| m)
}

/// Whether trait `t` is a built-in capability's interface, or binds a built-in's name
/// (`Alloc` binds `alloc`): the names no capability declaration may take (R1059, #4663).
pub(crate) fn built_in_name(t: &str) -> Option<&'static str> {
    if t == "Allocator" {
        return Some("alloc");
    }
    let b = capability_binding(t);
    BUILT_IN
        .iter()
        .copied()
        .find(|n| capability_type(n) == t || *n == b)
}

/// Whether `it` is marked `@capability`.
fn is_capability(it: &j::Item) -> bool {
    it.decorators.iter().any(|d| d.path == ["capability"])
}

impl Scope {
    /// The scope of `m`, a linked module, with `libraries` the capability traits the linker
    /// resolved as foreign libraries.
    pub(crate) fn of(m: &j::Module, links: &crate::package::Linked) -> Scope {
        let mut s = Scope {
            traits: HashMap::new(),
            libraries: links.cap_libraries.iter().cloned().collect(),
        };
        for it in &m.items {
            match &it.kind {
                j::ItemKind::Trait(t) if !links.is_std(&t.name) => {
                    let own = crate::package::own_name(&t.name).to_owned();
                    let d = s.traits.entry(own).or_default();
                    if is_capability(it) {
                        d.capability = true;
                    } else {
                        d.plain_in.insert(home(&t.name).to_owned());
                    }
                }
                j::ItemKind::Extern(x) => {
                    s.libraries.insert(uses_trait(&x.lib));
                }
                _ => {}
            }
        }
        s
    }

    /// What the capability name `n`, a binding or a trait, means in an item of the module whose
    /// path its name starts with is `at` ([`home`]); `None` where that is not known, so no trait
    /// of the module is told apart by its module.
    pub(crate) fn means(&self, n: &str, at: Option<&str>) -> Means {
        let t = uses_trait(n);
        let built_in = if n.starts_with(char::is_uppercase) {
            built_in_type(n)
        } else {
            BUILT_IN.contains(&n)
        };
        let d = self.traits.get(&t);
        // A plain trait of the item's own module is the one Yan Core reads the name as.
        let plain_here = d.is_some_and(|d| at.is_some_and(|m| d.plain_in.contains(m)));
        if built_in {
            // A `@capability` trait of the name is reported at the trait.
            return if plain_here {
                Means::Hidden(t)
            } else {
                Means::BuiltIn
            };
        }
        if d.is_some_and(|d| d.capability) {
            Means::User
        } else if self.libraries.contains(&t) {
            Means::Library
        } else if plain_here {
            Means::PlainTrait(t)
        } else {
            Means::Nothing
        }
    }

    /// The diagnostic for capability name `n` written at `at` of item `item`, if it names no
    /// capability, or a built-in that a trait of the module hides.
    fn report(&self, n: &str, at: Span, item: &str, cx: &mut Cx) {
        let here = (!item.is_empty()).then(|| home(item));
        let msg = match self.means(n, here) {
            Means::BuiltIn | Means::User | Means::Library => return,
            Means::Hidden(t) => {
                let msg = yan_diag::message("E346.hidden", &[("n", n), ("t", &t)]);
                return cx.err(HIDES, at, item, msg);
            }
            Means::PlainTrait(t) => {
                yan_diag::message("E200.capability_plain_trait", &[("n", n), ("t", &t)])
            }
            Means::Nothing => {
                let t = uses_trait(n);
                let to = yan_names::normalized_type_name(&t);
                match self.traits.get(&to) {
                    // An acronym binding that N07's rename left behind (`h_t_t_p_client`).
                    Some(d) if d.capability && to != t => {
                        let b = capability_binding(&to);
                        yan_diag::message("E200.capability_renamed", &[("n", n), ("b", &b)])
                    }
                    _ => yan_diag::message("E200.capability_undeclared", &[("n", n), ("t", &t)]),
                }
            }
        };
        cx.err("E200", at, item, msg);
    }
}

/// The span of `n`, a capability written in the `uses` of the item named at `name`: the whole
/// word after ` uses ` on the name's line, or the name when it is not written there (an
/// inferred or set-expanded entry, or a signature over several lines). A capability set's
/// members are found after its ` uses ` the same way.
pub(crate) fn entry_span(cx: &Cx, name: Span, n: &str) -> Span {
    word_span(cx, name, n, " uses ")
}

/// The span of the whole word `w` on the line of `at`, after the first `after` on it, or `at`.
pub(crate) fn word_span(cx: &Cx, at: Span, w: &str, after: &str) -> Span {
    let line = cx.src.lines().nth(at.line as usize - 1).unwrap_or("");
    let from = line.find(after).map_or(0, |k| k + after.len());
    let Some(k) = word_at(line, from, w) else {
        return at;
    };
    let col = k as u32 + 1;
    Span {
        line: at.line,
        col,
        end_line: at.line,
        end_col: col + w.len() as u32,
    }
}

/// The byte offset of `w` as a whole word in `line`, at or after `from`.
fn word_at(line: &str, from: usize, w: &str) -> Option<usize> {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    line[from.min(line.len())..]
        .match_indices(w)
        .map(|(k, _)| k + from)
        .find(|&k| {
            !line[..k].chars().next_back().is_some_and(ident)
                && !line[k + w.len()..].chars().next().is_some_and(ident)
        })
}

/// The functions of item `it` that carry a `uses`: the function, an impl's methods and
/// subscripts, a trait's signatures and derived methods.
fn functions(it: &j::Item) -> Vec<&j::FuncDef> {
    match &it.kind {
        j::ItemKind::Func(f) | j::ItemKind::Sub(f) | j::ItemKind::Lemma(f) => vec![f],
        j::ItemKind::Impl(i) => i.fns.iter().chain(&i.subs).map(|(_, f)| f).collect(),
        j::ItemKind::Trait(t) => (t.sigs.iter())
            .chain(t.derived.iter().flatten())
            .map(|(_, f)| f)
            .collect(),
        _ => Vec::new(),
    }
}

/// The capability names of `m`, a linked module before its capability sets expand, that its own
/// items write (copies are checked in their own modules): each `uses` entry, each member of a
/// capability set at the set, and each `@capability` trait's own name (E346).
pub(crate) fn check(m: &j::Module, cx: &mut Cx) {
    let scope = Scope::of(m, &cx.links);
    one_trait_per_name(m, cx);
    let sets: HashSet<&str> = (m.items.iter())
        .filter_map(|it| match &it.kind {
            j::ItemKind::Type(t) if matches!(t.rhs, j::TypeRhs::Caps(_)) => Some(t.name.as_str()),
            _ => None,
        })
        .collect();
    for it in m.items.iter().filter(|it| !it.span.is_pulled()) {
        match &it.kind {
            j::ItemKind::Trait(t) if is_capability(it) && !cx.links.is_std(&t.name) => {
                if let Some(b) = built_in_name(crate::package::own_name(&t.name)) {
                    let msg = yan_diag::message("E346.trait", &[("t", &t.name), ("b", b)]);
                    // At the trait's name, which Yan's item span starts before (`trait Io`).
                    let own = crate::package::own_name(&t.name);
                    let at = word_span(cx, it.name_span, own, "trait ");
                    cx.err(HIDES, at, &t.name, msg);
                }
            }
            j::ItemKind::Type(t) => {
                if let j::TypeRhs::Caps(cs) = &t.rhs {
                    for c in cs {
                        if let [n] = c.path.as_slice()
                            && !sets.contains(n.as_str())
                        {
                            let at = entry_span(cx, it.name_span, n);
                            scope.report(n, at, &t.name, cx);
                        }
                    }
                }
            }
            _ => {}
        }
        for f in functions(it) {
            let Some(j::Uses::Caps(cs)) = &f.uses else {
                continue;
            };
            for c in cs {
                // A qualified capability is E017 where it is written; a set is checked at its
                // declaration.
                let [n] = c.path.as_slice() else { continue };
                if sets.contains(n.as_str()) {
                    continue;
                }
                let at = entry_span(cx, f.name_span, n);
                scope.report(n, at, &f.name, cx);
            }
        }
    }
}

/// E346 where `m` holds two `@capability` traits of one name, its own or copies: `uses counter` and
/// `with counter` would mean both (R1651, #5107). It is at its own trait, or, where both are
/// copies, at the first item of `m` that implements one, or its first item. A unit that holds two
/// stops, and each of its modules is checked with what it reaches (RFC 0187 D4).
fn one_trait_per_name(m: &j::Module, cx: &mut Cx) {
    let mut of: BTreeMap<&str, Vec<&j::Item>> = BTreeMap::new();
    for it in m.items.iter().filter(|it| is_capability(it)) {
        if let j::ItemKind::Trait(t) = &it.kind
            && !cx.links.is_std(&t.name)
        {
            of.entry(crate::package::own_name(&t.name))
                .or_default()
                .push(it);
        }
    }
    for (name, its) in of.into_iter().filter(|(_, its)| its.len() > 1) {
        let (copies, own): (Vec<&j::Item>, Vec<&j::Item>) =
            its.into_iter().partition(|it| it.span.is_pulled());
        let message = |a: &j::Item, b: &j::Item| {
            let (a, b) = (a.kind.name(), b.kind.name());
            yan_diag::message("E346.twice", &[("t", a), ("other", b), ("n", name)])
        };
        if let Some(first) = copies.first().or(own.first()) {
            for it in own.iter().filter(|it| *it != first) {
                let at = word_span(cx, it.name_span, name, "trait ");
                cx.err(HIDES, at, it.kind.name(), message(it, first));
            }
        }
        if let ([a, b, ..], []) = (copies.as_slice(), own.as_slice()) {
            let mut ours = m.items.iter().filter(|it| !it.span.is_pulled());
            let implements = |it: &&j::Item| {
                let t = match &it.kind {
                    j::ItemKind::Impl(i) => i.trait_.join("."),
                    _ => return false,
                };
                copies.iter().any(|c| c.kind.name() == t)
            };
            if let Some(it) = ours.clone().find(implements).or_else(|| ours.next()) {
                cx.err(HIDES, it.name_span, it.kind.name(), message(b, a));
            }
        }
    }
}

/// The names written in a callable type's `uses` at `at` (R1555), checked as a function's
/// entries are, once per place.
pub(crate) fn callable(scope: &Scope, names: &[String], at: Span, cx: &mut Cx) {
    if at.is_pulled() {
        return;
    }
    for n in names.iter().filter(|n| *n != crate::fn_uses::NONE) {
        let place = word_span(cx, at, n, "uses");
        let before = cx.diags.len();
        scope.report(n, place, "", cx);
        // The same type may be lowered more than once (a signature and its body).
        if cx.diags.len() > before {
            let new = cx.diags.last().expect("pushed").clone();
            if cx.diags[..before]
                .iter()
                .any(|d| d.code == new.code && d.span == new.span && d.message == new.message)
            {
                cx.diags.pop();
            }
        }
    }
}

/// The capability names of `m`, a module of hand-written Yan Core: a `cap` parameter's type is
/// E200 at its function when it is no built-in capability's interface, no trait of the module and
/// no library of one of its extern blocks; a trait of the module, not `@std`, that a `cap` names
/// is E346 at the trait when it is named like a built-in (7.1, #4663, #4678).
pub fn check_yir(file: &str, m: &y::Module) -> Vec<Diagnostic> {
    let own = |p: &[String]| p.last().cloned().unwrap_or_default();
    let traits: HashMap<String, &y::Item> = (m.items.iter())
        .filter_map(|it| match &it.kind {
            y::ItemKind::Trait(t) => Some((own(&t.path), it)),
            _ => None,
        })
        .collect();
    let libraries: HashSet<String> = (m.items.iter())
        .filter_map(|it| match &it.kind {
            y::ItemKind::Extern(x) => Some(capability_type(&x.lib)),
            _ => None,
        })
        .collect();
    let mut fns: Vec<&y::FnDef> = Vec::new();
    for it in &m.items {
        match &it.kind {
            y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => fns.push(f),
            y::ItemKind::Inst(i) => fns.push(&i.def),
            y::ItemKind::Impl(i) => fns.extend(&i.fns),
            y::ItemKind::Trait(t) => fns.extend(t.sigs.iter().chain(t.derived.iter().flatten())),
            _ => {}
        }
    }
    let module = m.path.join(".");
    let mut out = Vec::new();
    let mut hidden: Vec<String> = Vec::new();
    for f in fns {
        for p in &f.params {
            let y::Param::Cap { ty, .. } = p else {
                continue;
            };
            let t = own(&ty.path);
            let std = |it: &y::Item| yan_core::trait_call::is_std_declaration(it);
            match traits.get(&t) {
                Some(it) if built_in_type(&t) && !std(it) => {
                    if !hidden.contains(&t) {
                        hidden.push(t);
                    }
                }
                Some(_) => {}
                None if built_in_type(&t) || libraries.contains(&t) => {}
                None => {
                    let msg = yan_diag::message(
                        "E200.capability_undeclared",
                        &[("n", &capability_binding(&t)), ("t", &t)],
                    );
                    let item = format!("{module}.{}", f.path.join("."));
                    out.push(
                        Diagnostic::error("E200", file, f.name_span, "", msg).with_item(&item),
                    );
                }
            }
        }
    }
    for t in hidden {
        let it = traits[&t];
        let b = built_in_name(&t).unwrap_or("");
        let msg = yan_diag::message("E346.core_trait", &[("t", &t), ("b", b)]);
        let item = format!("{module}.{t}");
        out.push(Diagnostic::error(HIDES, file, it.span, "", msg).with_item(&item));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn built_in_names_cover_interfaces_and_bindings() {
        assert_eq!(built_in_name("Io"), Some("io"));
        assert_eq!(built_in_name("CryptoRand"), Some("crypto_rand"));
        assert_eq!(built_in_name("Allocator"), Some("alloc"));
        assert_eq!(built_in_name("Alloc"), Some("alloc"));
        assert_eq!(built_in_name("Shield"), Some("shield"));
        assert_eq!(built_in_name("Counter"), None);
        assert_eq!(built_in_name("HttpClient"), None);
    }

    fn means(src: &str, n: &str) -> Means {
        let (m, d) = yan_yag::parse("t.yag", src, false);
        assert!(
            d.iter().all(|d| d.severity != yan_diag::Severity::Error),
            "{d:?}"
        );
        Scope::of(&m.expect("parses"), &Default::default()).means(n, Some(""))
    }

    #[test]
    fn a_name_means_a_built_in_a_capability_trait_a_library_or_nothing() {
        let src = "@capability
trait Counter:
    def bump(self: Self) -> int: ...

trait Plain:
    def go(self: Self) -> int: ...

trait Io:
    def poke(self: Self) -> int: ...
";
        assert_eq!(means(src, "counter"), Means::User);
        assert_eq!(means(src, "Counter"), Means::User);
        assert_eq!(means(src, "plain"), Means::PlainTrait("Plain".into()));
        assert_eq!(means(src, "nosuch"), Means::Nothing);
        assert_eq!(means(src, "fs"), Means::BuiltIn);
        assert_eq!(means(src, "io"), Means::Hidden("Io".into()));
    }
}
