//! A function used as a value (#4461). Elaboration makes a function `f` used as a value, as `[inc]`
//! or `key=len`, the lambda that calls it, and names its parameter k `_f_k` (yan-elab
//! `lower/rhs.rs`). No surface can write that name (E110: a value name is lowercase words joined
//! by single underscores), so a lambda whose parameters are all so named and whose body calls `f`
//! with them in order is the one elaboration inserted, and raise prints `f` as written (R565).
//! Printing the lambda instead would print the minted names, which the printed file rejects.

use super::*;

/// The expression raise makes of a closure with parameters `params` and the one expression
/// `body`: the function elaboration made it from, or the lambda.
pub(super) fn value(params: Vec<Name>, body: Expr) -> Expr {
    match function(&params, &body) {
        Some(f) => f,
        None => e(ExprKind::Lambda(params, Box::new(body))),
    }
}

/// The function a lambda with `params` and `body` calls, when it is one elaboration inserted for
/// that function used as a value: its callee as a call of it prints. A function that fails is
/// called with `?` (R1339).
fn function(params: &[Name], body: &Expr) -> Option<Expr> {
    let f = minted(params)?;
    let call = match &body.kind {
        ExprKind::Try(x) => x,
        _ => body,
    };
    let ExprKind::Call(callee, args) = &call.kind else {
        return None;
    };
    let forwarded = args.len() == params.len()
        && args.iter().zip(params).all(|(a, p)| {
            matches!(&a.kind, ArgKind::Expr(x) if matches!(&x.kind, ExprKind::Name(n) if n == p))
        });
    let named = match &callee.kind {
        ExprKind::Name(n) | ExprKind::Attr(_, n, _) => n == f,
        _ => false,
    };
    (forwarded && named).then(|| (**callee).clone())
}

/// The `f` of parameters named `_f_0`, `_f_1`, ... in order, as elaboration names them.
fn minted(params: &[Name]) -> Option<&str> {
    let mut f = None;
    for (k, p) in params.iter().enumerate() {
        let (g, i) = p.strip_prefix('_')?.rsplit_once('_')?;
        if i != k.to_string() || g.is_empty() || f.is_some_and(|f| f != g) {
            return None;
        }
        f = Some(g);
    }
    f
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(ns: &[&str]) -> Vec<Name> {
        ns.iter().map(|n| (*n).to_owned()).collect()
    }

    fn call_of(f: Expr, ps: &[&str]) -> Expr {
        call(f, ps.iter().map(|p| arg(name(p))).collect())
    }

    #[test]
    fn only_the_lambda_elaboration_makes_of_a_function_prints_as_the_function() {
        let ps = names(&["_add_0", "_add_1"]);
        let calls = call_of(name("add"), &["_add_0", "_add_1"]);
        let made = value(ps.clone(), calls.clone());
        assert!(matches!(&made.kind, ExprKind::Name(n) if n == "add"));
        // `?` of a function that fails (R1339).
        let fails = e(ExprKind::Try(Box::new(calls)));
        assert!(matches!(&value(ps.clone(), fails).kind, ExprKind::Name(n) if n == "add"));
        // Arguments out of order, another callee, a written parameter name or a parameter
        // numbered out of order is a lambda the author wrote.
        let swapped = value(ps.clone(), call_of(name("add"), &["_add_1", "_add_0"]));
        assert!(matches!(swapped.kind, ExprKind::Lambda(..)));
        let other = value(ps, call_of(name("sub"), &["_add_0", "_add_1"]));
        assert!(matches!(other.kind, ExprKind::Lambda(..)));
        let written = value(names(&["x"]), call_of(name("x"), &["x"]));
        assert!(matches!(written.kind, ExprKind::Lambda(..)));
        assert_eq!(minted(&names(&["_f_1"])), None);
        assert_eq!(minted(&names(&["_add_2_0", "_add_2_1"])), Some("add_2"));
        assert_eq!(minted(&names(&["_f_0", "_g_1"])), None);
    }
}
