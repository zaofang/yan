//! The std types a std item names, resolved in std (17.2, R1498, R1274, R801; #4110).
//!
//! A type name written in a module resolves to the module's own type before a std type
//! (R1274), and a std item's signature and fields are written in std, so they resolve in std
//! whatever the calling module declares: `chr(n: int) -> char fail EncodingError` fails with
//! `std.encoding`'s `EncodingError` beside a module's own `class EncodingError`, as a callee's
//! types resolve in the callee's scope in Rust, OCaml and Python modules. Elaboration declares
//! one std type per bare name in the module, so a std type that a std item the module reaches
//! names, and that the module declares too, is copied in under its full path
//! `std.<module>.<name>`, which no module item can take. A std type the module declares a type
//! of the name of is copied in whether or not the module reaches it, so a bare std name in Yan
//! Core is std's only where no copy of it is declared, and every engine tells the module's own
//! type from std's by that (`yan_core::std_origin`, #4188).

use std::collections::{HashMap, HashSet};

use yan_hir as j;

use crate::ty::Ty;

use super::{STD, own_names, reached};

/// The std types the module shadows that its std items name, by bare name, to the Core name
/// their copy has, `std.<module>.<name>`; and the std types the copies' fields name that the
/// module meets nowhere else, each to its bare name, so that it is declared too.
pub(crate) type Shadow = HashMap<String, String>;

/// A handler call's `ActorError` (RFC 0056 D1), each by the std module that declares it: like
/// [`FULL`], [`TRANSPORT`] and [`EXPIRY`], failures elaboration adds to a form that no std
/// signature types.
pub(crate) const ACTOR_ERROR: [(&str, &str); 4] = [
    ("error", "Stopped"),
    ("error", "Timeout"),
    ("error", "Cancelled"),
    ("error", "Deadlock"),
];
/// Why a send to a full `Reject` mailbox failed (R976).
pub(crate) const FULL: (&str, &str) = ("actor", "Full");
/// The transport part of `RemoteError` (R408).
pub(crate) const TRANSPORT: [(&str, &str); 3] = [
    ("cluster", "Unreachable"),
    ("cluster", "Rejected"),
    ("cluster", "SchemaMismatch"),
];
/// A cancel scope's expiry and a shield's (R472).
pub(crate) const EXPIRY: [(&str, &str); 2] = [("error", "Timeout"), ("error", "ShieldTimeout")];

/// Every failure of [`ACTOR_ERROR`], [`FULL`], [`TRANSPORT`] and [`EXPIRY`]. A module may meet
/// one through a handle whose type it never names (one another module's function returns), so
/// each is in the [`Shadow`] of every module that declares a type of its name (#4145).
const SYNTHESIZED: [(&str, &str); 10] = [
    ACTOR_ERROR[0],
    ACTOR_ERROR[1],
    ACTOR_ERROR[2],
    ACTOR_ERROR[3],
    FULL,
    TRANSPORT[0],
    TRANSPORT[1],
    TRANSPORT[2],
    EXPIRY[0],
    EXPIRY[1],
];

/// The [`Shadow`] of `m`: the std classes and sums that `m` declares under the same name and
/// that a std function `m` reaches names in its signature, a field of a std type that `m`
/// declares (`registered`, by bare name) or of such a shadowed type names, `m` names through
/// their module (`encoding.EncodingError`, R1274), or elaboration adds as a failure
/// ([`SYNTHESIZED`]); and every other std class and sum `m` declares a type or variant of the
/// name of (#4188).
pub(super) fn of(m: &j::Module, registered: &[&str]) -> Shadow {
    let own = own_names(m);
    let mut todo: Vec<String> = (crate::refs::of(m).qualified.into_iter())
        .filter_map(|(module, n)| super::std_key(&module, &n))
        .collect();
    // The failures elaboration adds where no std signature names them (#4145).
    todo.extend(
        SYNTHESIZED
            .iter()
            .filter_map(|(module, n)| super::std_key(module, n)),
    );
    // Every std class and sum the module declares a type or variant of the name of, reached or
    // not, so that a bare name in Yan Core is std's only where no copy of it is declared and
    // every engine tells the module's own type from std's (#4188).
    todo.extend(
        (own.iter())
            .filter(|n| STD.classes.contains_key(**n) || is_sum(n))
            .map(|n| (*n).to_owned()),
    );
    for (_, d) in reached(m) {
        for p in &d.def.params {
            if let j::Param::Value { ty, .. } = p {
                names(ty, &mut todo);
            }
        }
        if let Some(r) = &d.def.ret {
            r.ty.iter().chain(&r.fail).for_each(|t| names(t, &mut todo));
        }
    }
    for n in registered {
        fields(n, &mut todo);
    }
    let mut out = Shadow::new();
    let mut seen = HashSet::new();
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) || !own.contains(n.as_str()) {
            continue;
        }
        let module = STD
            .classes
            .get(&n)
            .map(|c| c.module)
            .or_else(|| STD.sums.get(&n).map(|(m, _)| *m));
        let Some(module) = module else { continue };
        out.insert(n.clone(), yan_core::std_copy::path(module, &n));
        fields(&n, &mut todo);
    }
    // A copy's fields resolve in std, so a std type they name that the module neither declares
    // nor meets otherwise is declared under its bare name: `std.error.Stopped`'s `StopReason`
    // (#4145).
    let mut need: Vec<String> = Vec::new();
    out.keys().for_each(|n| fields(n, &mut need));
    while let Some(n) = need.pop() {
        let std = STD.classes.contains_key(&n) || STD.sums.contains_key(&n);
        if !std || own.contains(n.as_str()) || registered.contains(&n.as_str()) {
            continue;
        }
        if out.insert(n.clone(), n.clone()).is_none() {
            fields(&n, &mut need);
        }
    }
    out
}

impl crate::Globals {
    /// The name std type `name` has in this module: its copy `std.<module>.<name>` where the
    /// module declares a type of that name too ([`Shadow`]), else `name`. Elaboration names a
    /// std type it synthesizes or recognizes (a failure, a lenient reading) through this, so a
    /// module's own type of that name is never taken for std's (R1498, R1274, #4125).
    pub(crate) fn std_name<'a>(&'a self, name: &'a str) -> &'a str {
        self.std_shadow.get(name).map_or(name, String::as_str)
    }

    /// Std type `name` as a type of this module ([`Self::std_name`]).
    pub(crate) fn std_ty(&self, name: &str) -> Ty {
        Ty::Data(self.std_name(name).to_owned())
    }

    /// Std module `module`'s type `name` as a type of this module: [`Self::std_ty`] of its
    /// name in std ([`super::std_key`]), so `("actor", "Full")` is std.actor's `Full` beside
    /// std.chan's `Full[T]` and beside a module's own `Full` (#4145).
    pub(crate) fn std_ty_of(&self, (module, name): (&str, &str)) -> Ty {
        let key = super::std_key(module, name);
        self.std_ty(key.as_deref().unwrap_or(name))
    }

    /// Whether `t` is std type `name`: its copy where the module shadows it, else `name` where
    /// the module declares no type of that name, since a module's own type hides std's (R1274).
    pub(crate) fn is_std(&self, t: &Ty, name: &str) -> bool {
        let Ty::Data(n) = t else { return false };
        let own = (self.records.contains_key(n) && !self.std_records.contains(n))
            || (self.sums.contains_key(n) && !self.std_sums.contains(n));
        n == self.std_name(name) && !own
    }

    /// The std sum of std module `module` that declares variant `v`, by its name in this module
    /// ([`Self::std_name`]), when the module has it: `math.Up` names std `Round`'s `Up`, the
    /// copy's beside a module's own `Round` (R1274, #4125).
    pub(crate) fn std_variant_sum(&self, module: &str, v: &str) -> Option<&str> {
        let (name, _) = (STD.sums.iter())
            .filter(|(_, (m, t))| {
                *m == module
                    && matches!(&t.rhs, j::TypeRhs::Sum(vs) if vs.iter().any(|x| x.name == v))
            })
            .min_by_key(|(name, _)| name.as_str())?;
        self.qualified_variant(self.std_name(name), v)
    }

    /// Whether failure `e` is std type `name` or a union with it as a member.
    pub(crate) fn fails_std(&self, e: &Ty, name: &str) -> bool {
        match e {
            Ty::Union(ms) => ms.iter().any(|m| self.is_std(m, name)),
            e => self.is_std(e, name),
        }
    }
}

/// The bare name of `name`: the std type a copy under its full path stands for, else `name`.
pub(crate) fn bare(name: &str) -> &str {
    let last = yan_core::std_copy::bare(name);
    let module =
        (STD.classes.get(last).map(|c| c.module)).or_else(|| STD.sums.get(last).map(|(m, _)| *m));
    if module.is_some_and(|m| yan_core::std_copy::path(m, last) == name) {
        last
    } else {
        name
    }
}

/// Whether `name` is the full path of a std type: the copy of one a module shadows, or one
/// whose bare name another std type holds ([`super::std_key`]). It reads as the module path
/// that names it, `actor.Full` (R1274, #4145).
pub(crate) fn is_std_path(name: &str) -> bool {
    name.starts_with("std.")
        && (bare(name) != name || STD.classes.contains_key(name) || STD.sums.contains_key(name))
}

/// Whether `name` is a std sum type by its bare name, not a union alias or another type.
fn is_sum(name: &str) -> bool {
    (STD.sums.get(name)).is_some_and(|(_, t)| matches!(t.rhs, j::TypeRhs::Sum(_)))
}

/// The type names the fields of std class or sum `name` write.
fn fields(name: &str, out: &mut Vec<String>) {
    if let Some(c) = STD.classes.get(name) {
        c.class.fields.iter().for_each(|f| names(&f.ty, out));
    }
    if let Some((
        _,
        j::TypeDef {
            rhs: j::TypeRhs::Sum(vs),
            ..
        },
    )) = STD.sums.get(name)
    {
        let fs = vs.iter().flat_map(|v| &v.fields);
        fs.for_each(|f| names(&f.ty, out));
    }
}

/// The type names `t` writes, a std one written through `std.<module>` by its last segment.
fn names(t: &j::Type, out: &mut Vec<String>) {
    match t {
        j::Type::Named { path, args } | j::Type::Dyn { path, args } => {
            match path.as_slice() {
                [n] => out.push(n.clone()),
                [std, _, n] if std == "std" => out.push(n.clone()),
                _ => {}
            }
            for a in args {
                if let j::TArg::Type(t) = a {
                    names(t, out);
                }
            }
        }
        j::Type::Callable {
            params, ret, fail, ..
        } => {
            params.iter().chain([&**ret]).for_each(|p| names(p, out));
            fail.iter().for_each(|p| names(p, out));
        }
        j::Type::Call { .. } | j::Type::None => {}
    }
}
