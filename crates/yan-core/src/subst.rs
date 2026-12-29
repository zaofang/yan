//! Substitution of type parameters in Core types, and the canonical instance text.

use std::collections::HashMap;

use crate::ast::*;
use crate::printer;

pub type Env = HashMap<String, TArg>;

/// The binding of `ps` to `args`, positionally.
pub fn env(ps: &[TParam], args: &[TArg]) -> Env {
    ps.iter()
        .zip(args)
        .map(|(p, a)| (p.name.clone(), a.clone()))
        .collect()
}

/// Replaces the parameters of `env` in `t`; `expr` rewrites the predicate of a refined type. A
/// path of several names bound in `env` whole, such as `Self.Item`, is an associated type and is
/// replaced too (R1216).
pub fn ty(t: &mut Type, env: &Env, expr: &mut dyn FnMut(&mut Expr)) {
    ty_checked(t, env, expr, &mut |_| Ok::<_, std::convert::Infallible>(())).unwrap()
}

pub(crate) fn ty_checked<E>(
    t: &mut Type,
    env: &Env,
    expr: &mut dyn FnMut(&mut Expr),
    before_clone: &mut impl FnMut(&Type) -> Result<(), E>,
) -> Result<(), E> {
    match t {
        Type::Named(n) => {
            if n.args.is_empty()
                && let Some(TArg::Type(c)) = env.get(&n.path.join("."))
            {
                before_clone(c)?;
                *t = c.clone();
                return Ok(());
            }
            targs_checked(&mut n.args, env, expr, before_clone)?;
        }
        Type::Dyn(n) => targs_checked(&mut n.args, env, expr, before_clone)?,
        Type::Tuple(ts) | Type::Union(ts) => {
            for t in ts {
                ty_checked(t, env, expr, before_clone)?;
            }
        }
        Type::Fn(f) => {
            for (_, t) in &mut f.params {
                ty_checked(t, env, expr, before_clone)?;
            }
            ty_checked(&mut f.ret, env, expr, before_clone)?;
            if let Some(t) = &mut f.fail {
                ty_checked(t, env, expr, before_clone)?;
            }
        }
        Type::Refined {
            ty: inner, pred, ..
        } => {
            ty_checked(inner, env, expr, before_clone)?;
            expr(pred);
        }
    }
    Ok(())
}

/// As [`ty`] for arguments; a bare parameter bound to a `Nat` becomes that `Nat`.
pub fn targs(args: &mut [TArg], env: &Env, expr: &mut dyn FnMut(&mut Expr)) {
    targs_checked(args, env, expr, &mut |_| {
        Ok::<_, std::convert::Infallible>(())
    })
    .unwrap()
}

fn targs_checked<E>(
    args: &mut [TArg],
    env: &Env,
    expr: &mut dyn FnMut(&mut Expr),
    before_clone: &mut impl FnMut(&Type) -> Result<(), E>,
) -> Result<(), E> {
    for a in args {
        let TArg::Type(t) = a else { continue };
        if let Type::Named(n) = t
            && let ([p], []) = (n.path.as_slice(), n.args.as_slice())
            && let Some(c @ TArg::Nat(_)) = env.get(p)
        {
            *a = c.clone();
        } else {
            ty_checked(t, env, expr, before_clone)?;
        }
    }
    Ok(())
}

/// `t` with the parameters `ps` replaced by `args`.
pub fn apply(t: &Type, ps: &[TParam], args: &[TArg]) -> Type {
    let mut t = t.clone();
    ty(&mut t, &env(ps, args), &mut |_| {});
    t
}

/// Binds the parameters `ps` in `env` so that `pat` becomes `t` (10.2, RFC 0114): how the
/// for-type of a generic impl selects an instance. False when no binding does.
pub fn matches(pat: &Type, t: &Type, ps: &[TParam], env: &mut Env) -> bool {
    let bind = |p: &Name, a: TArg, env: &mut Env| match env.get(p) {
        Some(prev) => *prev == a,
        None => {
            env.insert(p.clone(), a);
            true
        }
    };
    let param = |t: &Type| match t {
        Type::Named(n) if n.args.is_empty() && n.path.len() == 1 => {
            ps.iter().find(|p| p.name == n.path[0]).map(|p| &p.name)
        }
        _ => None,
    };
    if let Some(p) = param(pat) {
        return bind(p, TArg::Type(t.clone()), env);
    }
    match (pat, t) {
        (Type::Named(a), Type::Named(b)) => {
            a.path == b.path
                && a.args.len() == b.args.len()
                && a.args.iter().zip(&b.args).all(|(x, y)| match (x, y) {
                    (TArg::Type(x), TArg::Type(y)) => matches(x, y, ps, env),
                    (TArg::Type(x), TArg::Nat(_)) => {
                        param(x).is_some_and(|p| bind(p, y.clone(), env))
                    }
                    (x, y) => x == y,
                })
        }
        (Type::Tuple(a), Type::Tuple(b)) | (Type::Union(a), Type::Union(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(x, y)| matches(x, y, ps, env))
        }
        (Type::Fn(a), Type::Fn(b)) => {
            a.par == b.par
                && a.once == b.once
                && a.params.len() == b.params.len()
                && a.uses == b.uses
                && a.fail.is_some() == b.fail.is_some()
                && a.params
                    .iter()
                    .zip(&b.params)
                    .all(|((c, x), (d, y))| c == d && matches(x, y, ps, env))
                && matches(&a.ret, &b.ret, ps, env)
                && a.fail
                    .iter()
                    .zip(&b.fail)
                    .all(|(x, y)| matches(x, y, ps, env))
        }
        _ => pat == t,
    }
}

/// Binds the parameters `ps` in `env` so that `a` and `b` become one type (10.2, R1229): how two
/// impls of one trait overlap. A parameter may stand on either side, so the two must name their
/// parameters apart. False when no binding does: a parameter is never bound to a type that
/// names it.
pub fn unify(a: &Type, b: &Type, ps: &[TParam], env: &mut Env) -> bool {
    let param = |t: &Type| match t {
        Type::Named(n) if n.args.is_empty() && n.path.len() == 1 => ps
            .iter()
            .find(|p| p.name == n.path[0])
            .map(|p| p.name.clone()),
        _ => None,
    };
    let bound = |t: &Type, env: &Env| match param(t).and_then(|p| env.get(&p)) {
        Some(TArg::Type(t)) => Some(t.clone()),
        _ => None,
    };
    if let Some(a) = bound(a, env) {
        return unify(&a, b, ps, env);
    }
    if let Some(b) = bound(b, env) {
        return unify(a, &b, ps, env);
    }
    let bind = |p: String, t: &Type, env: &mut Env| {
        let mut t = t.clone();
        ty(&mut t, env, &mut |_| {});
        if param(&t).as_ref() == Some(&p) {
            return true;
        }
        if names(&t, &p) {
            return false;
        }
        env.insert(p, TArg::Type(t));
        true
    };
    match (param(a), param(b)) {
        (Some(p), _) => return bind(p, b, env),
        (None, Some(p)) => return bind(p, a, env),
        _ => {}
    }
    let args = |x: &[TArg], y: &[TArg], env: &mut Env| {
        x.len() == y.len()
            && x.iter().zip(y).all(|(x, y)| match (x, y) {
                (TArg::Type(x), TArg::Type(y)) => unify(x, y, ps, env),
                (x, y) => x == y,
            })
    };
    match (a, b) {
        (Type::Named(x), Type::Named(y)) | (Type::Dyn(x), Type::Dyn(y)) => {
            x.path == y.path && args(&x.args, &y.args, env)
        }
        (Type::Tuple(x), Type::Tuple(y)) | (Type::Union(x), Type::Union(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(x, y)| unify(x, y, ps, env))
        }
        // Any other type is one type only as written, read at the bindings made so far.
        _ => {
            let read = |t: &Type| {
                let mut t = t.clone();
                ty(&mut t, env, &mut |_| {});
                printer::ty(&t)
            };
            read(a) == read(b)
        }
    }
}

/// Whether `t` names `p`: a type parameter, `Self`, or the root of an associated type `p.A`.
pub fn names(t: &Type, p: &str) -> bool {
    printer::ty(t)
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .any(|w| w == p)
}

/// Canonical text of the instance of the item `path` at `args`: `S[i64]`.
pub fn instance(path: &Path, args: &[TArg]) -> String {
    printer::ty(&Type::Named(Named {
        path: path.clone(),
        args: args.to_vec(),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(p: &str, args: Vec<TArg>) -> Type {
        Type::Named(Named {
            path: vec![p.into()],
            args,
        })
    }

    fn param(n: &str) -> TParam {
        TParam {
            comptime: false,
            name: n.into(),
            kind: Kind::Type,
            bounds: vec![],
        }
    }

    #[test]
    fn replaces_nested_parameters() {
        let t = Type::Tuple(vec![
            named("T", vec![]),
            named("List", vec![TArg::Type(named("T", vec![]))]),
        ]);
        let got = apply(&t, &[param("T")], &[TArg::Type(named("i64", vec![]))]);
        assert_eq!(printer::ty(&got), "Tuple(i64, List[i64])");
    }

    #[test]
    fn replaces_an_associated_type_and_tells_what_a_type_names() {
        let assoc = Type::Named(Named {
            path: vec!["Self".into(), "Item".into()],
            args: vec![],
        });
        let mut t = named("List", vec![TArg::Type(assoc)]);
        assert!(names(&t, "Self") && !names(&t, "Sel"));
        let env: Env = [("Self.Item".to_owned(), TArg::Type(named("i64", vec![])))].into();
        ty(&mut t, &env, &mut |_| {});
        assert_eq!(printer::ty(&t), "List[i64]");
        assert!(!names(&t, "Self"));
    }

    #[test]
    fn instance_text_is_the_key() {
        let s = instance(&vec!["S".into()], &[TArg::Type(named("i64", vec![]))]);
        assert_eq!(s, "S[i64]");
    }
}
