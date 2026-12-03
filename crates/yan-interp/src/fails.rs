//! A `?` may pass up only a failure of its function's declared fail type (8.1): a failure outside
//! it, such as the `Timeout` of a blocking std call in a function that declares only `Cancelled`
//! (W863, R1111), panics `contract` with the text of `contract.undeclared_failure`, on every
//! backend (decision #2726). Native code decides it from the failure's shape; the interpreter
//! erases types, so it decides it from the name a failure value carries, a record's or a sum
//! variant's, against the names the declared type admits.

use std::collections::HashMap;
use std::rc::Rc;

use yan_core::ast::{Item, Name, Type};
use yan_core::facts::{Body, Decl};

use crate::{R, Value};

/// The records, sums and newtypes of a module and of the prelude, by path.
pub(crate) fn decls(items: &[Item]) -> HashMap<String, Decl> {
    yan_core::prelude::items()
        .iter()
        .chain(items)
        .filter_map(|it| yan_core::facts::decl(&it.attrs, &it.kind))
        .collect()
}

/// The names of the failure values the declared fail type `ty` admits, or `None` when a value
/// does not show its type by name: a member that is a type parameter, a `dyn` or function type,
/// a tuple, a scalar or std type with no declaration here, or a newtype the interpreter erases.
/// Such a `?` is left to the static checks (E310), as there is nothing to compare.
pub(crate) fn admitted(decls: &HashMap<String, Decl>, ty: &Type) -> Option<Rc<[Name]>> {
    let mut out = Vec::new();
    names(decls, ty, &mut out)?;
    Some(out.into())
}

fn names(decls: &HashMap<String, Decl>, ty: &Type, out: &mut Vec<Name>) -> Option<()> {
    match ty {
        Type::Union(ms) => ms.iter().try_for_each(|m| names(decls, m, out)),
        Type::Refined { ty, .. } => names(decls, ty, out),
        Type::Named(n) => match &decls.get(&n.path.join("."))?.body {
            Body::Record(_) => {
                out.push(n.path.last()?.clone());
                Some(())
            }
            Body::Sum(vs) => {
                out.extend(vs.iter().map(|(v, _)| v.clone()));
                Some(())
            }
            Body::Newtype(_) | Body::Capability { .. } => None,
        },
        Type::Tuple(_) | Type::Dyn(_) | Type::Fn(_) => None,
    }
}

/// `Ok` when the failure `e` leaving a function whose fail type admits `own` is one of them; the
/// `contract.undeclared_failure` panic otherwise. A value that is no record or variant is not
/// compared: every member `own` lists is one, so the static checks already placed it.
pub(crate) fn check(own: Option<&[Name]>, e: &Value) -> R<()> {
    let (Some(own), Value::Data { name, .. }) = (own, e) else {
        return Ok(());
    };
    // A constant's variant may carry its qualified path (`const_value`).
    let short = name.rsplit('.').next().unwrap_or(name);
    if own.iter().any(|n| n == short) {
        Ok(())
    } else {
        crate::panic("contract.undeclared_failure")
    }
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
        let (kind, text) = yan_rt::panic_text::describe("contract.undeclared_failure", &[]);
        assert_eq!(run(1), Err(format!("panic({kind}): {text}")));
    }
}
