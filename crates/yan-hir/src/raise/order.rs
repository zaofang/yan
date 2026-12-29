//! Source order of effects across folded temporaries (#3675). Elaboration binds each argument's
//! temporary in source order and passes them in parameter order, so `f(b=g(), a=h())` becomes
//! `_t1 = g(); _t2 = h(); f(_t2, _t1)`. Folding both into the call would print `h()` first.

use super::*;

/// No effect: a closure, a literal, or a std call without capabilities or `inout` arguments.
pub(super) fn pure(rhs: &y::Rhs) -> bool {
    matches!(rhs, y::Rhs::Closure(_) | y::Rhs::Atom(y::Atom::Lit(..)))
        || matches!(rhs, y::Rhs::Call(c)
            if c.path.first().is_some_and(|p| p == "std")
                && c.args.iter().all(|a| matches!(a, y::Arg::Value(y::Conv::Let, ..))))
}

/// A call that is not `pure`: the only right-hand side with an effect of its own.
fn effect(rhs: &y::Rhs) -> bool {
    matches!(
        rhs,
        y::Rhs::Call(_) | y::Rhs::Try(_) | y::Rhs::Propagate { .. }
    ) && !pure(rhs)
}

/// Whether folding the temporary `n` bound to the effectful `rhs` into its one read in `rest`
/// would move it after an effect bound later: a temporary bound between them that has an effect,
/// or carries one folded in, is read before `n` in the same statement.
pub(super) fn read_late(rhs: &y::Rhs, n: &str, rest: &[y::Stmt]) -> bool {
    if !effect(rhs) {
        return false;
    }
    let mut carrying = std::collections::HashSet::new();
    for s in rest {
        let mut uses = HashMap::new();
        count_stmts(std::slice::from_ref(s), &mut uses);
        if uses.contains_key(n) {
            return reads(s)
                .iter()
                .take_while(|m| m.as_str() != n)
                .any(|m| carrying.contains(m));
        }
        if let y::StmtKind::Let {
            pat: y::Pat::Bind(m),
            rhs,
            ..
        } = &s.kind
            && generated(m)
            && (effect(rhs) || uses.keys().any(|u| carrying.contains(u)))
        {
            carrying.insert(m.clone());
        }
    }
    false
}

/// The names statement `s` reads directly, its callee first (#4461) and then in argument order;
/// empty for a compound statement.
fn reads(s: &y::Stmt) -> Vec<String> {
    use y::StmtKind as K;
    let mut out = Vec::new();
    let atom = |a: &y::Atom, out: &mut Vec<String>| {
        if let y::Atom::Name(n, _) = a {
            out.push(n.clone());
        }
    };
    let place = |p: &y::Place, out: &mut Vec<String>| {
        out.push(p.root.clone());
        for pr in &p.projs {
            if let y::Proj::Index(a) = pr {
                atom(a, out);
            }
        }
    };
    let call = |c: &y::Call, out: &mut Vec<String>| {
        out.extend(callee::temporary(c).map(str::to_owned));
        for a in &c.args {
            match a {
                y::Arg::Value(_, a, _) => atom(a, out),
                y::Arg::Place(p, _) => place(p, out),
                y::Arg::Cap(..) => {}
            }
        }
    };
    match &s.kind {
        K::Let { rhs, .. } | K::Rhs(rhs) | K::Assign { rhs, .. } => match rhs {
            y::Rhs::Call(c) | y::Rhs::Try(c) | y::Rhs::Propagate { call: c, .. } => {
                call(c, &mut out)
            }
            y::Rhs::Ctor(y::Ctor::Named { fields, .. }) => {
                fields.iter().for_each(|(_, a)| atom(a, &mut out))
            }
            y::Rhs::Ctor(y::Ctor::Tuple(xs)) => xs.iter().for_each(|a| atom(a, &mut out)),
            _ => {}
        },
        K::Become(c) => call(c, &mut out),
        _ => {}
    }
    out
}
