//! A `?` may pass up only a failure of its function's declared fail type (8.1): a failure outside
//! it, such as the `Timeout` of a blocking std call in a function that declares only `Cancelled`
//! (W863, R1111), panics `contract` with the text of `contract.undeclared_failure`, on every
//! backend (decision #2726). Native code decides it from the failure's shape; the interpreter
//! erases types, so it decides it from the name a failure value carries, a record's or a sum
//! variant's, against the names the declared type admits.
//!
//! A generic function's fail type may name its type parameters (`fail E`), whose instance only
//! the call knows: native code decides such a `?` per instance. The interpreter runs one code for
//! every instance, so each caller passes, as a hidden argument after the declared ones, the names
//! the instance of each such parameter admits (#2734).

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use yan_core::ast::{FnDef, Item, ItemKind, Name, TArg, Type};
use yan_core::facts::{Body, Decl};
use yan_core::path::Node;

use crate::compile::Reg;
use crate::{R, Value};

/// The records, sums and newtypes of a module and of the prelude, by path.
pub(crate) fn decls(items: &[Item]) -> HashMap<String, Decl> {
    yan_core::prelude::items()
        .iter()
        .chain(items)
        .filter_map(|it| yan_core::facts::decl(&it.attrs, &it.kind))
        .collect()
}

/// What a fail type admits that a failure value can show: the record and variant names its
/// values carry, and the type parameters (of `tparams`) whose instance's names a caller passes.
pub(crate) struct Admits {
    pub names: Vec<Name>,
    pub params: Vec<Name>,
}

/// What the fail type `ty` admits, or `None` when a member's values may carry a name it does not
/// show: a type parameter outside `tparams`, a `dyn` type, a capability, or a std type with no
/// declaration here. Such a `?` is left to the static checks (E310), as there is nothing to
/// compare. A scalar, tuple or function member adds no name, as its values carry none, and a
/// newtype, which the interpreter erases, admits what its base type admits (#2734 item 2).
pub(crate) fn admits(decls: &HashMap<String, Decl>, ty: &Type, tparams: &[Name]) -> Option<Admits> {
    let mut out = Admits {
        names: Vec::new(),
        params: Vec::new(),
    };
    names(decls, ty, tparams, &mut out)?;
    Some(out)
}

fn names(
    decls: &HashMap<String, Decl>,
    ty: &Type,
    tparams: &[Name],
    out: &mut Admits,
) -> Option<()> {
    match ty {
        Type::Union(ms) => ms.iter().try_for_each(|m| names(decls, m, tparams, out)),
        Type::Refined { ty, .. } => names(decls, ty, tparams, out),
        Type::Named(n)
            if n.args.is_empty() && matches!(n.path.as_slice(), [p] if tparams.contains(p)) =>
        {
            out.params.push(n.path[0].clone());
            Some(())
        }
        Type::Named(n)
            if n.args.is_empty()
                && matches!(n.path.as_slice(), [p] if NAMELESS.contains(&p.as_str())) =>
        {
            Some(())
        }
        Type::Named(n) => match decls.get(&n.path.join("."))?.at(&n.args) {
            // A std copy's values carry its full path, never a module's own type's name
            // (`yan_core::std_origin`, #4110, #4188).
            Body::Record(_) => {
                let name = yan_core::std_origin::value_name(&n.path);
                out.names.push(compared(&name).to_owned());
                Some(())
            }
            Body::Sum(vs) => {
                out.names.extend(vs.into_iter().map(|(v, _)| v));
                Some(())
            }
            Body::Newtype(base) => names(decls, &base, tparams, out),
            Body::Capability { .. } => None,
        },
        Type::Tuple(_) | Type::Fn(_) => Some(()),
        Type::Dyn(_) => None,
    }
}

/// The scalar types: their values are no record or variant, so they carry no name.
const NAMELESS: [&str; 22] = [
    "i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128", "f16", "bf16", "f32",
    "f64", "f128", "bool", "char", "Str", "Bytes", "Unit", "Never", "bigint",
];

/// What a `?` compares a failure with: nothing, the names its function's fail type admits, or
/// those and the names the caller passed for type parameters, in the frame's registers `regs`.
#[derive(Clone, Debug)]
pub(crate) enum Own {
    Unchecked,
    Names(Rc<[Name]>),
    Params(Rc<[Name]>, Rc<[Reg]>),
}

impl Own {
    /// The comparison at a `?` in a function whose fail type is `fail`, with the hidden
    /// registers `regs` of its type parameters.
    pub(crate) fn of(decls: &HashMap<String, Decl>, fail: &Type, regs: &[(Name, Reg)]) -> Own {
        let tparams: Vec<Name> = regs.iter().map(|(n, _)| n.clone()).collect();
        let Some(a) = admits(decls, fail, &tparams) else {
            return Own::Unchecked;
        };
        if a.params.is_empty() {
            return Own::Names(a.names.into());
        }
        let at = a
            .params
            .iter()
            .map(|p| regs.iter().find(|(n, _)| n == p).map(|(_, r)| *r))
            .collect::<Option<Vec<Reg>>>();
        match at {
            Some(at) => Own::Params(a.names.into(), at.into()),
            None => Own::Unchecked,
        }
    }
}

/// The hidden argument that gives a callee the names an instance of one of its type parameters
/// admits: a list of the names, or `Unit` when they are not known.
pub(crate) fn names_value(names: &[Name]) -> Value {
    Value::List(
        names
            .iter()
            .map(|n| Value::Str(n.as_str().into()))
            .collect(),
    )
}

/// The part of the name of a record or variant that is compared. In a package a record of another
/// module has its module's path before it in one segment, `lib.Refused`, and a constant's variant
/// may carry its qualified path (`const_value`); a std copy's value carries its full path, which is
/// its name (#4188).
fn compared(name: &str) -> &str {
    match name.strip_prefix("std.") {
        Some(_) => name,
        None => name.rsplit('.').next().unwrap_or(name),
    }
}

/// `Ok` when the failure `e` leaving a function whose fail type admits `own` is one of them; the
/// `contract.undeclared_failure` panic otherwise. A value that is no record or variant is not
/// compared: every member `own` lists is one, so the static checks already placed it. `frame`
/// holds the registers of `Own::Params`; one the caller left `Unit` leaves `e` unchecked.
pub(crate) fn check(own: &Own, frame: &[Value], e: &Value) -> R<()> {
    let Value::Data { name, .. } = e else {
        return Ok(());
    };
    let short = compared(name);
    let admitted = match own {
        Own::Unchecked => return Ok(()),
        Own::Names(ns) => ns.iter().any(|n| n == short),
        Own::Params(ns, regs) => {
            let mut any = ns.iter().any(|n| n == short);
            for r in regs.iter() {
                match frame.get(*r as usize) {
                    Some(Value::List(vs)) => {
                        any |= vs
                            .iter()
                            .any(|v| matches!(v, Value::Str(n) if &**n == short));
                    }
                    _ => return Ok(()),
                }
            }
            any
        }
    };
    if admitted {
        Ok(())
    } else {
        crate::panic("contract.undeclared_failure")
    }
}

/// A generic function of the module: its type parameters, its declared parameter count, and the
/// type parameters whose instance's failure names its callers pass, in order.
#[derive(Debug)]
pub(crate) struct Generic {
    pub tparams: Vec<Name>,
    pub arity: usize,
    pub hidden: Vec<Name>,
}

/// For each generic function by name, the type parameters a `?` in it compares failures with:
/// those its fail type names, and those it passes on as the only member of a callee's such
/// parameter (`g[E]` where `g` has `fail E`), to a fixed point. A function with none is absent.
pub(crate) fn generics(decls: &HashMap<String, Decl>, items: &[Item]) -> HashMap<Name, Generic> {
    let fns: HashMap<Name, (&Item, &FnDef)> = items
        .iter()
        .filter_map(|it| match &it.kind {
            ItemKind::Fn(f) if !f.tparams.is_empty() => Some((f.path.join("."), (it, f))),
            _ => None,
        })
        .collect();
    let tparams = |f: &FnDef| -> Vec<Name> { f.tparams.iter().map(|t| t.name.clone()).collect() };
    let mut hidden: HashMap<Name, HashSet<Name>> = HashMap::new();
    for (k, (_, f)) in &fns {
        if let Some(a) = f.fail.as_ref().and_then(|t| admits(decls, t, &tparams(f)))
            && !a.params.is_empty()
        {
            hidden.entry(k.clone()).or_default().extend(a.params);
        }
    }
    loop {
        let mut grew = false;
        for (k, (it, f)) in &fns {
            let mine = tparams(f);
            let mut found = Vec::new();
            yan_core::path::walk(it, &mut |_, n| {
                let Node::Call(c) = n else { return };
                let callee = c.path.join(".");
                let (Some(want), Some((_, g))) = (hidden.get(&callee), fns.get(&callee)) else {
                    return;
                };
                for q in want {
                    let Some(i) = g.tparams.iter().position(|t| &t.name == q) else {
                        continue;
                    };
                    if let Some(TArg::Type(t)) = c.targs.get(i)
                        && let Some(a) = admits(decls, t, &mine)
                        && a.names.is_empty()
                        && let [p] = a.params.as_slice()
                    {
                        found.push(p.clone());
                    }
                }
            });
            let set = hidden.entry(k.clone()).or_default();
            for p in found {
                grew |= set.insert(p);
            }
        }
        if !grew {
            break;
        }
    }
    hidden
        .into_iter()
        .filter(|(_, ps)| !ps.is_empty())
        .map(|(k, ps)| {
            let f = fns[&k].1;
            let tps = tparams(f);
            let hidden = tps.iter().filter(|t| ps.contains(*t)).cloned().collect();
            let g = Generic {
                tparams: tps,
                arity: f.params.len(),
                hidden,
            };
            (k, g)
        })
        .collect()
}

#[cfg(test)]
mod selftest {
    use crate::Stop;

    /// `g` fails `A` when `n` is 0 and `B` otherwise; `f` declares only `A` and passes `g`'s
    /// failure up with `?`, so the `B` is outside its fail type (8.1, #2726).
    const SRC: &str = "module t
record A {}
record B {}

fn g(let n: i64) -> i64 fail A | B {
    let z: bool = eq_i64(let n, let 0)
    if z {
        let a: A = A {}
        fail a
    }
    let b: B = B {}
    fail b
}

fn f(let n: i64) -> i64 fail A {
    let x: i64 = g(let n)?
    ret x
}

fn main(cap io: Io) -> Unit {
    let r: Result[i64, A] = try f(let N)
    match r {
        Ok { value: v } => {
            std.io.print(cap io, let \"ok\")
        }
        Err { error: e } => {
            std.io.print(cap io, let \"A\")
        }
    }
    ret ()
}
";

    fn run(n: i64) -> Result<(i32, String), String> {
        let (m, d) = yan_core::parse("t.yir", &SRC.replace("let N", &format!("let {n}")));
        assert!(d.is_empty(), "{d:?}");
        let mut out = Vec::new();
        match crate::run(&m.expect("parses"), &mut out) {
            Ok(s) => Ok((s, String::from_utf8(out).expect("utf-8"))),
            Err(Stop::Panic(p)) => Err(format!("panic({}): {}", p.kind, p.message)),
            Err(_) => Err("stopped".into()),
        }
    }

    #[test]
    fn a_declared_failure_passes_up() {
        assert_eq!(run(0), Ok((0, "A\n".into())));
    }

    #[test]
    fn an_undeclared_failure_panics_contract() {
        assert_eq!(run(1), Err(contract()));
    }

    /// `f` as the failing edge of a lent call lowers `?` (R765): the call caught as a `Result`
    /// and its failure raised by `fail`, which compares it as a `?` does.
    #[test]
    fn a_fail_of_an_undeclared_failure_panics_contract() {
        let caught = "let r: Result[i64, A | B] = try g(let n)
    match r {
        Ok { value: v } => {
            ret v
        }
        Err { error: e } => {
            fail e
        }
    }";
        let run = |n: i64| {
            let src = SRC
                .replace("let x: i64 = g(let n)?\n    ret x", caught)
                .replace("let N", &format!("let {n}"));
            assert!(src.contains("try g"));
            let (m, d) = yan_core::parse("t.yir", &src);
            assert!(d.is_empty(), "{d:?}");
            let mut out = Vec::new();
            match crate::run(&m.expect("parses"), &mut out) {
                Ok(s) => Ok((s, String::from_utf8(out).expect("utf-8"))),
                Err(Stop::Panic(p)) => Err(format!("panic({}): {}", p.kind, p.message)),
                Err(_) => Err("stopped".into()),
            }
        };
        assert_eq!(run(0), Ok((0, "A\n".into())));
        assert_eq!(run(1), Err(contract()));
    }

    fn contract() -> String {
        let (kind, text) = yan_rt::panic_text::describe("contract.undeclared_failure", &[]);
        format!("panic({kind}): {text}")
    }

    /// `g` as in `SRC`; `f` passes its failure up into `fail F`, where `F` is written over
    /// `DECLS` and the generic `p[E]` calls `f` through `q[E]` (#2734).
    const GENERIC: &str = "module t
record A {}
record B {}
DECLS

fn g(let n: i64) -> i64 fail A | B {
    let z: bool = eq_i64(let n, let 0)
    if z {
        let a: A = A {}
        fail a
    }
    let b: B = B {}
    fail b
}

fn f[E: Type](let n: i64) -> i64 fail F {
    let x: i64 = g(let n)?
    ret x
}

fn q[E: Type](let n: i64) -> i64 fail E {
    let x: i64 = f[E](let n)?
    ret x
}

fn main(cap io: Io) -> Unit {
    let r: Result[i64, A | B] = try CALL(let N)
    match r {
        Ok { value: v } => {
            std.io.print(cap io, let \"ok\")
        }
        Err { error: e } => {
            std.io.print(cap io, let \"err\")
        }
    }
    ret ()
}
";

    fn generic(decls: &str, fail: &str, call: &str, n: i64) -> Result<String, String> {
        let src = GENERIC
            .replace("DECLS", decls)
            .replace("fail F", &format!("fail {fail}"))
            .replace("CALL", call)
            .replace("let N", &format!("let {n}"));
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        let mut out = Vec::new();
        match crate::run(&m.expect("parses"), &mut out) {
            Ok(_) => Ok(String::from_utf8(out).expect("utf-8")),
            Err(Stop::Panic(p)) => Err(format!("panic({}): {}", p.kind, p.message)),
            Err(_) => Err("stopped".into()),
        }
    }

    #[test]
    fn a_type_parameter_admits_what_its_instance_admits() {
        let ok = || Ok("err\n".to_owned());
        assert_eq!(generic("", "E", "f[A]", 0), ok());
        assert_eq!(generic("", "E", "f[A]", 1), Err(contract()));
        assert_eq!(generic("", "E", "f[A | B]", 1), ok());
        // Through a generic caller, which passes on what its own caller gave.
        assert_eq!(generic("", "E", "q[A]", 0), ok());
        assert_eq!(generic("", "E", "q[A]", 1), Err(contract()));
        assert_eq!(generic("", "E", "q[B]", 1), ok());
        // A parameter beside named members.
        assert_eq!(generic("", "E | B", "f[A]", 1), ok());
        assert_eq!(generic("", "E | B", "f[B]", 0), Err(contract()));
    }

    #[test]
    fn a_newtype_admits_its_base_and_a_scalar_admits_no_name() {
        let ok = || Ok("err\n".to_owned());
        assert_eq!(generic("newtype W = A", "W", "f[A]", 0), ok());
        assert_eq!(generic("newtype W = A", "W", "f[A]", 1), Err(contract()));
        assert_eq!(generic("", "A | Str", "f[A]", 0), ok());
        assert_eq!(generic("", "A | Str", "f[A]", 1), Err(contract()));
    }
}
