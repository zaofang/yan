//! What a call passes on of what its arguments hold, decided at the caller from the callee's
//! signature alone (R1435, parametricity): a parameter whose type does not show what it holds
//! passes its argument into the call's result and into each `var` argument that can hold it. A
//! user function's signature is its definition's; a std function's is its declaration in the std
//! sources, the one each backend runs (`yan_core::std_call`), so a std container holds what is put
//! into it and gives it back on a read (R1550). `loans` follows a std callee's borrows by its
//! `from` clause instead (`views::lent_positions`), and reads only a user callee here.

use std::borrow::Cow;
use std::collections::HashSet;

use yan_core::ast::{Call, Conv, FnDef, Named, Param, TArg, Type};
use yan_std::registry::{self, Id, Mode};

use super::{Globals, own, views};

/// A callee's signature as what it passes on reads it.
pub(super) struct Sig<'m> {
    tps: HashSet<String>,
    /// Each parameter's convention and declared type, in order: `None` for a capability, and for
    /// a std parameter Core has no spelling for here (`yan_core::std_call::params`).
    pub(super) params: Vec<Option<(Conv, Cow<'m, Type>)>>,
    /// The result: `None` for a std result Core has no spelling for here, which nothing passes
    /// into.
    pub(super) ret: Option<Cow<'m, Type>>,
    /// A std function: a std type it names holds what its type arguments name, whatever type it
    /// is, as no check sees an intrinsic's body.
    std: bool,
}

impl<'m> Sig<'m> {
    pub(super) fn of(f: &'m FnDef) -> Self {
        Sig {
            tps: f.tparams.iter().map(|t| t.name.clone()).collect(),
            params: (f.params.iter())
                .map(|p| match p {
                    Param::Value { conv, ty, .. } => Some((*conv, Cow::Borrowed(ty))),
                    Param::Cap { .. } => None,
                })
                .collect(),
            ret: Some(Cow::Borrowed(&f.ret)),
            std: false,
        }
    }

    /// The signature of the std intrinsic or capability operation `id`, over its own type
    /// parameters; `None` for a scalar op.
    fn of_std(id: Id) -> Option<Sig<'static>> {
        let (names, _) = registry::params(registry::entry(id))?;
        let ret = yan_core::std_call::declared(id).map(|(_, ret)| Cow::Borrowed(ret));
        let own: Vec<TArg> = (names.iter())
            .map(|n| {
                TArg::Type(Type::Named(Named {
                    path: vec![(*n).to_owned()],
                    args: Vec::new(),
                }))
            })
            .collect();
        let modes = registry::param_modes(id)?;
        let types = yan_core::std_call::params(id, &own);
        let params = (modes.iter().zip(types))
            .map(|((_, mode), ty)| {
                let conv = match mode {
                    Mode::Let => Conv::Let,
                    Mode::Var => Conv::Inout,
                    Mode::Take => Conv::Sink,
                    // A capability passes no value (7.2), as a function's `cap` parameter.
                    Mode::Cap => return None,
                };
                Some((conv, Cow::Owned(ty?)))
            })
            .collect();
        Some(Sig {
            tps: names.iter().map(|n| (*n).to_owned()).collect(),
            params,
            ret,
            std: true,
        })
    }

    /// The positions of the value parameters that pass what their argument holds into a value of
    /// type `to` (`passes_into`): its sources (R1435), the capabilities its closures capture
    /// (R1525), their failures (R1536) and the auto traits they lack (R1292).
    pub(super) fn passing(&self, g: &Globals<'_>, to: &Type) -> Vec<usize> {
        (self.params.iter().enumerate())
            .filter(|(_, p)| {
                p.as_ref()
                    .is_some_and(|(_, ty)| self.passes_into(g, ty, to))
            })
            .map(|(k, _)| k)
            .collect()
    }

    /// Whether a parameter of type `p` passes what its argument holds into a value of type `to`
    /// while its own type does not show it (R1435): a closure or lazy iterator reaches a value
    /// that can hold a closure or a view (#3555); a value of a type parameter reaches one that
    /// can hold a closure, or whose type mentions a parameter it yields.
    fn passes_into(&self, g: &Globals<'_>, p: &Type, to: &Type) -> bool {
        let tps = &self.tps;
        views::shows_fn(p) && views::carries_view(g, to)
            || own::mentions(p, tps) && views::holds_fn(g, to)
            || (tps.iter())
                .any(|n| yields(p, n, self.std) && own::mentions(to, &HashSet::from([n.clone()])))
    }
}

/// Whether type `t` hands out values of the type parameter `p`: it is `p`, holds it, or is a
/// closure that returns one. The types a closure takes are not what it holds. A user function's
/// declared record or sum hides what it holds (R1416 checks it in the callee); a std type, with
/// `std`, holds its type arguments.
fn yields(t: &Type, p: &str, std: bool) -> bool {
    match t {
        Type::Named(n) if n.args.is_empty() && n.path.len() == 1 && n.path[0] == p => true,
        Type::Named(n)
            if std
                || views::is_container(n)
                || matches!(n.path.as_slice(), [b] if b == "View" || b == "MutView") =>
        {
            (n.args.iter()).any(|a| matches!(a, TArg::Type(t) if yields(t, p, std)))
        }
        Type::Fn(f) => yields(&f.ret, p, std),
        Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(|t| yields(t, p, std)),
        Type::Refined { ty, .. } => yields(ty, p, std),
        _ => false,
    }
}

/// The user function call `c` reaches, whose definition decides what the call passes on.
pub(super) fn user_callee<'m>(g: &Globals<'m>, c: &Call) -> Option<&'m FnDef> {
    if c.path.first().is_none_or(|s| s == "std") {
        return None;
    }
    g.function(&c.path.join(".")).map(|(_, f)| f)
}

/// The signature of the callee `c` reaches: a user function's, or a std function's declaration,
/// the definition the module carries of one written in Yan (`std.list.extend`) or an intrinsic's.
pub(super) fn callee<'m>(g: &Globals<'m>, c: &Call) -> Option<Sig<'m>> {
    if c.path.first().is_none_or(|s| s != "std") {
        return user_callee(g, c).map(Sig::of);
    }
    let path = c.path.join(".");
    let mut sig = match g.function(&path) {
        Some((_, f)) => Sig {
            std: true,
            ..Sig::of(f)
        },
        None => Sig::of_std(registry::id(&path)?)?,
    };
    // A view a std call returns lends the places it is made from (`Cx::lent_by`, RFC 0221) and
    // holds none of their closures itself: what they hold stays with them, and a read through
    // the view reads them (`Cx::read_through`, #4369).
    if sig.ret.as_ref().is_some_and(|t| g.ctors.is_view(t)) {
        sig.ret = None;
    }
    Some(sig)
}
