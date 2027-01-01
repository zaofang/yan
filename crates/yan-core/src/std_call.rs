//! The Core result type of a call of a std intrinsic or capability operation (R561), from the
//! one declaration of it in the std sources (`yan_std::registry::result`), spelled in Yan Core
//! through the projection table (16.3). The elaborator types the same declarations; its
//! selftest checks that the two agree on every result this module spells.

use std::sync::LazyLock;

use yan_names::{Surface, type_row};
use yan_std::registry::{self, ENTRIES, Id};

use crate::ast::*;

/// The std calls the elaborator writes that no std source declares, which the backends run
/// themselves: a type's reified handle and a stage-0 error (sorted).
pub const BUILTIN: [&str; 2] = ["std.meta.compile_error", "std.meta.type_of"];

/// The std calls a collecting `par for` lowers to, plain and `concurrent`, whose closure argument
/// is the body (RFC 0145 D3): Yan Core's one spelling of a `par for` (3, 9.1).
pub const PAR_FOR: [&str; 2] = ["std.sched.par_map", "std.sched.par_map_concurrent"];

/// The std call that keeps the values of a `par for` with a condition, in order (RFC 0145 D3).
pub const PAR_FOR_KEEP: &str = "std.sched.drop_none";

/// The std calls a streaming (unit-bodied) `par for` lowers to, plain and `concurrent`, whose
/// closure argument is the body (RFC 0145 D4).
pub const PAR_EACH: [&str; 2] = ["std.sched.par_each", "std.sched.par_each_concurrent"];

/// Whether `path` is a `par for` entry point, collecting or streaming, whose closure argument
/// is the body (RFC 0145 D3, D4).
pub fn par_for_body(path: &str) -> bool {
    PAR_FOR.contains(&path) || PAR_EACH.contains(&path)
}

/// A declaration's type parameters and its result, in Core.
struct Declared {
    tparams: Vec<TParam>,
    ret: Type,
}

static DECLARED: LazyLock<Vec<Option<Declared>>> = LazyLock::new(|| {
    ENTRIES
        .iter()
        .map(|e| {
            let (tparams, ret) = registry::result(e)?;
            Some(Declared {
                ret: core(&parse(ret)?, &tparams)?,
                tparams: type_params(&tparams),
            })
        })
        .collect()
});

fn type_params(names: &[&str]) -> Vec<TParam> {
    names
        .iter()
        .map(|name| TParam {
            comptime: false,
            name: (*name).to_owned(),
            kind: Kind::Type,
            bounds: Vec::new(),
        })
        .collect()
}

/// The declared result of `id` and the type parameters it is written over; `None` where Core has
/// no spelling for it here (a std record or sum, a callable, an error union).
pub fn declared(id: Id) -> Option<(&'static [TParam], &'static Type)> {
    let d = DECLARED.get(usize::from(id.0))?.as_ref()?;
    Some((&d.tparams, &d.ret))
}

/// The result of a call of `id` at type arguments `targs`: the declared result with them
/// substituted. `None` where [`declared`] is, or where the result names a type parameter and
/// `targs` does not give each one a type.
pub fn result(id: Id, targs: &[TArg]) -> Option<Type> {
    result_in(id, targs, &|_| false)
}

/// [`result`] in a module where `own` says which bare type names the module declares a type of:
/// the declaration is written in std, so a built-in std type it names beside such a type is
/// spelled by its full path (`crate::std_copy::in_module`, R1498, #4189) before `targs`, which
/// are the module's, are substituted.
pub fn result_in(id: Id, targs: &[TArg], own: &dyn Fn(&str) -> bool) -> Option<Type> {
    let (tparams, ret) = declared(id)?;
    let mut ret = ret.clone();
    crate::std_copy::in_module(&mut ret, own);
    if !tparams.iter().any(|p| crate::subst::names(&ret, &p.name)) {
        return Some(ret);
    }
    let typed = targs.len() == tparams.len() && targs.iter().all(|a| matches!(a, TArg::Type(_)));
    typed.then(|| crate::subst::apply(&ret, tparams, targs))
}

/// The Core type of each parameter of `id`'s declaration at type arguments `targs`, in order:
/// `None` for one Core has no spelling for here, or one over a type parameter that `targs` does
/// not give a type. A `Callable` parameter is a function type with `let` parameters and its
/// `par` and `once` kind; one nested in another type is `None`. Empty for a scalar op, whose
/// `sig` is its arity.
pub fn params(id: Id, targs: &[TArg]) -> Vec<Option<Type>> {
    params_in(id, targs, &|_| false)
}

/// [`params`] in a module where `own` says which bare type names the module declares a type of,
/// as [`result_in`] has it.
pub fn params_in(id: Id, targs: &[TArg], own: &dyn Fn(&str) -> bool) -> Vec<Option<Type>> {
    let Some((names, written)) = registry::params(registry::entry(id)) else {
        return Vec::new();
    };
    let tparams = type_params(&names);
    let typed = targs.len() == tparams.len() && targs.iter().all(|a| matches!(a, TArg::Type(_)));
    written
        .iter()
        .map(|w| {
            let written = parse(w)?;
            let t = match &written {
                Written::Callable {
                    par,
                    once,
                    params,
                    ret,
                } => Type::Fn(crate::ast::FnType {
                    par: *par,
                    once: *once,
                    params: (params.iter())
                        .map(|p| Some((crate::ast::Conv::Let, core(p, &names)?)))
                        .collect::<Option<_>>()?,
                    ret: Box::new(core(ret, &names)?),
                    uses: None,
                    fail: None,
                }),
                w => core(w, &names)?,
            };
            let mut t = t;
            crate::std_copy::in_module(&mut t, own);
            if !tparams.iter().any(|p| crate::subst::names(&t, &p.name)) {
                return Some(t);
            }
            typed.then(|| crate::subst::apply(&t, &tparams, targs))
        })
        .collect()
}

/// Whether each parameter of `id`'s declaration is written as a `Callable`, whose function type
/// [`params_in`] gives with `let` parameters and no `uses` or `fail`, which the declaration does
/// not spell; a parameter over a type parameter is not, whatever its type arguments are.
pub fn callable_params(id: Id) -> Vec<bool> {
    let Some((_, written)) = registry::params(registry::entry(id)) else {
        return Vec::new();
    };
    (written.iter())
        .map(|w| matches!(parse(w), Some(Written::Callable { .. })))
        .collect()
}

/// A Yan Agent type as a declaration writes it: a name at its arguments, a union, or a
/// `Callable` with its `par` and `once` prefixes (R436, R815).
#[derive(Debug, PartialEq)]
enum Written<'a> {
    Name(&'a str, Vec<Written<'a>>),
    Union(Vec<Written<'a>>),
    Callable {
        par: bool,
        once: bool,
        params: Vec<Written<'a>>,
        ret: Box<Written<'a>>,
    },
}

/// `s` read as one written type; `None` if any of it is left over or malformed.
fn parse(s: &str) -> Option<Written<'_>> {
    let mut rest = s;
    let t = union(&mut rest)?;
    rest.trim().is_empty().then_some(t)
}

fn union<'a>(s: &mut &'a str) -> Option<Written<'a>> {
    let mut members = vec![name(s)?];
    while let Some(r) = s.trim_start().strip_prefix('|') {
        *s = r;
        members.push(name(s)?);
    }
    Some(match members.len() {
        1 => members.pop()?,
        _ => Written::Union(members),
    })
}

fn name<'a>(s: &mut &'a str) -> Option<Written<'a>> {
    let t = s.trim_start();
    let end = t
        .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
        .unwrap_or(t.len());
    if end == 0 {
        return None;
    }
    let (n, mut r) = t.split_at(end);
    if matches!(n, "par" | "once" | "Callable") {
        *s = r;
        return callable(n, s);
    }
    let mut args = Vec::new();
    if let Some(inner) = r.trim_start().strip_prefix('[') {
        r = inner;
        loop {
            args.push(union(&mut r)?);
            let t = r.trim_start();
            if let Some(t) = t.strip_prefix(',') {
                r = t;
            } else {
                r = t.strip_prefix(']')?;
                break;
            }
        }
    }
    *s = r;
    Some(Written::Name(n, args))
}

/// The rest of a `Callable[[A, ..], R]` whose first word, `par`, `once` or `Callable`, has been
/// read.
fn callable<'a>(first: &str, s: &mut &'a str) -> Option<Written<'a>> {
    let par = first == "par";
    let mut once = first == "once";
    let mut word = first;
    while word != "Callable" {
        let t = s.trim_start();
        let end = t.find(|c: char| !c.is_alphanumeric()).unwrap_or(t.len());
        let (w, r) = t.split_at(end);
        match w {
            "once" if !once => once = true,
            "Callable" => {}
            _ => return None,
        }
        word = w;
        *s = r;
    }
    let mut r = s
        .trim_start()
        .strip_prefix('[')?
        .trim_start()
        .strip_prefix('[')?;
    let mut params = Vec::new();
    if let Some(t) = r.trim_start().strip_prefix(']') {
        r = t;
    } else {
        loop {
            params.push(union(&mut r)?);
            let t = r.trim_start();
            if let Some(t) = t.strip_prefix(',') {
                r = t;
            } else {
                r = t.strip_prefix(']')?;
                break;
            }
        }
    }
    r = r.trim_start().strip_prefix(',')?;
    let ret = union(&mut r)?;
    *s = r.trim_start().strip_prefix(']')?;
    Some(Written::Callable {
        par,
        once,
        params,
        ret: Box::new(ret),
    })
}

/// Built-in names Yan Agent and Yan Core spell alike, with the number of type arguments each
/// takes. The rest go through the projection table. `Addr` and `Ptr` are `core.ptr`'s (3.2, 6.6,
/// #4585).
const ALIKE: [(&str, usize); 12] = [
    ("Addr", 0),
    ("Ptr", 1),
    ("RawCell", 1),
    ("Uninit", 1),
    ("bool", 0),
    ("char", 0),
    ("StrView", 0),
    ("View", 1),
    ("MutView", 1),
    ("Option", 1),
    ("Result", 2),
    ("Type", 0),
];

/// `w` in Core: `T | None` is `Option[T]`, `None` alone is `Unit`, `tuple[..]` is a tuple, and a
/// built-in name is the table's Core spelling of it. `None` for anything else.
fn core(w: &Written, tparams: &[&str]) -> Option<Type> {
    let named = |path: &str, args: Vec<Type>| {
        Type::Named(Named {
            path: vec![path.to_owned()],
            args: args.into_iter().map(TArg::Type).collect(),
        })
    };
    let (n, args) = match w {
        Written::Union(ms) => {
            return match ms.as_slice() {
                [t, Written::Name("None", none)] | [Written::Name("None", none), t]
                    if none.is_empty() =>
                {
                    Some(named("Option", vec![core(t, tparams)?]))
                }
                _ => None,
            };
        }
        Written::Name(n, args) => (*n, args),
        // A function type nested in another is left unknown: Core may spell its conventions,
        // capabilities and failure otherwise than the declaration's text.
        Written::Callable { .. } => return None,
    };
    let args = args
        .iter()
        .map(|a| core(a, tparams))
        .collect::<Option<Vec<_>>>()?;
    match (n, args.len()) {
        ("None", 0) => Some(named("Unit", args)),
        ("tuple", k) if k > 0 => Some(Type::Tuple(args)),
        (p, 0) if tparams.contains(&p) => Some(named(p, args)),
        // Core spells these two ways, `bigint` for the scalar ops and `BigInt` in the table, and
        // `Actor[S]` for `Actor[S, Block]` (R974), so text that differs is no evidence of a
        // mismatch.
        ("bigint" | "Actor", _) => None,
        (n, k) if ALIKE.contains(&(n, k)) => Some(named(n, args)),
        (n, k) => {
            let row = type_row(n, Surface::Yag)?;
            (row.arity == k).then(|| named(row.yir, args))
        }
    }
}

#[cfg(test)]
mod selftest {
    use super::*;
    use crate::type_text;

    fn at(path: &str, targs: &[&str]) -> Option<String> {
        let targs: Vec<TArg> = targs
            .iter()
            .map(|t| {
                TArg::Type(Type::Named(Named {
                    path: vec![(*t).to_owned()],
                    args: Vec::new(),
                }))
            })
            .collect();
        result(registry::id(path)?, &targs).map(|t| type_text(&t).to_string())
    }

    #[test]
    fn a_std_result_is_spelled_in_core_at_its_type_arguments() {
        assert_eq!(at("std.text.view", &[]).as_deref(), Some("StrView"));
        assert_eq!(
            at("std.list.get", &["StrView"]).as_deref(),
            Some("Option[StrView]")
        );
        assert_eq!(at("std.list.len", &["StrView"]).as_deref(), Some("i64"));
        assert_eq!(at("std.list.new", &["Str"]).as_deref(), Some("List[Str]"));
        assert_eq!(
            at("std.dict.get", &["Str", "i64"]).as_deref(),
            Some("Option[i64]")
        );
        assert_eq!(at("std.io.print", &[]).as_deref(), Some("Unit"));
        assert_eq!(at("std.io.read_line", &[]).as_deref(), Some("Option[Str]"));
        assert_eq!(at("std.arena.alloc", &["i64"]).as_deref(), Some("Ref[i64]"));
        // The failure is not part of the result.
        assert_eq!(
            at("std.chan.receiver.recv", &["i64"]).as_deref(),
            Some("Option[i64]")
        );
    }

    #[test]
    fn a_std_parameter_is_spelled_in_core_at_the_type_arguments() {
        let at = |path: &str, targs: &[&str]| -> Vec<Option<String>> {
            let targs: Vec<TArg> = targs
                .iter()
                .map(|t| {
                    TArg::Type(Type::Named(Named {
                        path: vec![(*t).to_owned()],
                        args: Vec::new(),
                    }))
                })
                .collect();
            params(registry::id(path).unwrap(), &targs)
                .iter()
                .map(|t| t.as_ref().map(|t| type_text(t).to_string()))
                .collect()
        };
        let s = |t: &str| Some(t.to_owned());
        assert_eq!(
            at("std.str_slices.slice_clamped", &[]),
            [s("StrView"), s("Option[i64]"), s("Option[i64]")]
        );
        // A parameter that defaults to `None` is an `Option` all the same (#3966).
        assert_eq!(at("std.prelude.range", &[]), [s("i64"), s("Option[i64]")]);
        assert_eq!(at("std.list.get", &["Str"]), [s("List[Str]"), s("i64")]);
        // Without its type argument the list's parameter stays unknown.
        assert_eq!(at("std.list.get", &[]), [None, s("i64")]);
        assert!(at("add_checked_i64", &[]).is_empty());
        // A `Callable` is a function type of its kind (R815); one in a union stays unknown.
        assert_eq!(
            at("std.sync.once.get_or_init", &["Str"]),
            [s("Once[Str]"), s("once Fn() -> Str")]
        );
        assert_eq!(
            at("std.iter.ops.any", &["Str"]),
            [s("Iter[Str]"), s("Fn(let Str) -> bool")]
        );
        assert_eq!(at("std.prelude.min", &["i64", "i64"])[2], None);
    }

    #[test]
    fn a_result_core_cannot_spell_here_stays_unknown() {
        // A result over a type parameter the call does not give.
        assert_eq!(at("std.list.get", &[]), None);
        // A std sum.
        assert_eq!(at("std.chan.receiver.try_recv", &["i64"]), None);
        // A scalar op's `sig` is its arity; `yan_core::intrinsics` types those.
        assert_eq!(at("add_checked_i64", &[]), None);
    }

    #[test]
    fn written_types_parse_whole() {
        assert_eq!(
            parse("tuple[K, V] | None"),
            Some(Written::Union(vec![
                Written::Name(
                    "tuple",
                    vec![Written::Name("K", vec![]), Written::Name("V", vec![])]
                ),
                Written::Name("None", vec![]),
            ]))
        );
        assert_eq!(parse("list[T"), None);
        assert_eq!(
            parse("par once Callable[[T, int], U] | None"),
            Some(Written::Union(vec![
                Written::Callable {
                    par: true,
                    once: true,
                    params: vec![Written::Name("T", vec![]), Written::Name("int", vec![])],
                    ret: Box::new(Written::Name("U", vec![])),
                },
                Written::Name("None", vec![]),
            ]))
        );
        assert_eq!(parse("Callable[[], U]").map(|_| ()), Some(()));
        assert_eq!(parse("Callable[[T], U"), None);
        assert_eq!(parse("once list[T]"), None);
    }
}
