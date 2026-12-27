//! Fail-transparent closures (4.6): the facts every pass shares.

use crate::ast::*;

/// Whether `b` fails or propagates outside a closure of its own.
pub fn raises(b: &Block) -> bool {
    b.stmts.iter().any(|s| match &s.kind {
        StmtKind::Fail(_) => true,
        StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
            matches!(rhs, Rhs::Propagate { .. })
        }
        StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
            raises(then) || els.as_ref().is_some_and(raises)
        }
        StmtKind::Match { arms, .. } => arms.iter().any(|(_, b)| raises(b)),
        StmtKind::Par { blocks, .. } => blocks.iter().any(raises),
        StmtKind::Loop { body, .. }
        | StmtKind::Jp { body, .. }
        | StmtKind::With { body, .. }
        | StmtKind::Deadline { body, .. }
        | StmtKind::ComptimeFor { body, .. }
        | StmtKind::Unsafe(body) => raises(body),
        _ => false,
    })
}

/// The failure of the closure `c` bound at the type `ty` in a function failing with `around`,
/// when it is fail-transparent: bound at a function type without `fail`, it fails with its own
/// `fail` type, or with `around` when it has none and raises.
pub fn transparent(ty: &Type, c: &Closure, around: Option<&Type>) -> Option<Type> {
    if matches!(ty, Type::Fn(ft) if ft.fail.is_some()) {
        return None;
    }
    match &c.fail {
        Some(e) => Some(e.clone()),
        None if raises(&c.body) => around.cloned(),
        None => None,
    }
}

/// The failure a `?` or `fail` in the body of the closure `c` passes up into, when `c` is bound
/// at `ty` (`None`: not known) in a body that fails with `around` (R1544, RFC 0222 D2): its own
/// `fail` type, else that of the function type it is bound at (R1506), else `around`, since a
/// fail-transparent closure fails with the failure of the body that makes it (R1339). `None`:
/// the body cannot fail, and a raise in it has nowhere to go (E310, R1543).
pub fn body_fail(ty: Option<&Type>, c: &Closure, around: Option<&Type>) -> Option<Type> {
    let bound = match ty {
        Some(Type::Fn(ft)) => ft.fail.as_deref(),
        _ => None,
    };
    c.fail.as_ref().or(bound).or(around).cloned()
}

/// The local whose closure `rhs` holds unchanged: `Some { value: f }`, the form a std
/// function's optional closure parameter (`key=`) receives. The value fails as `f` does, so a
/// call that takes it takes a failing closure (R1173).
pub fn carried(rhs: &Rhs) -> Option<&str> {
    match rhs {
        Rhs::Ctor(Ctor::Named { path, fields, .. })
            if matches!(path.as_slice(), [s] if s == "Some")
                && let [(field, Atom::Name(f, _))] = fields.as_slice()
                && field == "value" =>
        {
            Some(f)
        }
        _ => None,
    }
}

/// The members of the failure of a call that takes a failing closure: the callee's and the
/// closure's. A closure that admits every member of the callee keeps its own order.
pub fn call_fail<T: Clone + PartialEq>(callee: &[T], closure: &[T]) -> Vec<T> {
    if callee.iter().all(|m| closure.contains(m)) {
        return closure.to_vec();
    }
    let mut ms = callee.to_vec();
    ms.extend(closure.iter().filter(|m| !callee.contains(m)).cloned());
    ms
}

fn members(t: &Type) -> &[Type] {
    match t {
        Type::Union(ts) => ts,
        t => std::slice::from_ref(t),
    }
}

/// [`call_fail`] over `fail` types; `callee` is `None` for a function without `fail`.
pub fn call_fail_type(callee: Option<&Type>, closure: &Type) -> Type {
    let mut ms = call_fail(callee.map_or(&[][..], members), members(closure));
    if ms.len() == 1 {
        ms.remove(0)
    } else {
        Type::Union(ms)
    }
}

/// Whether a failure of type `raised` passes into the failure `own` with no conversion (8.1):
/// `own` itself, a member of it, or a union of its members. A `?` without `via` injects only so,
/// and a `fail` statement raises only so (R1548); anything else is the `?`'s `From` (E310) or
/// the `fail` operand's type mismatch (E201).
pub fn injects(own: &Type, raised: &Type) -> bool {
    let text = crate::type_text;
    let own_ms: Vec<String> = members(own).iter().map(text).collect();
    text(own) == text(raised) || members(raised).iter().all(|m| own_ms.contains(&text(m)))
}

/// The built-in lazy iterator type `iter[T]`, spelled `Iter` in Core.
pub fn is_iter(t: &Type) -> bool {
    matches!(t, Type::Named(n) if matches!(n.path.as_slice(), [p] if p == "Iter"))
}

/// Whether a call of `path` that returns `ret` is a lazy std adapter (`map`, `filter`,
/// `take_while`, `flat_map`, `zip`, `itertools.accumulate`, ...): every std function that
/// returns an `iter` stores the closures and iterators it takes in the iterator it returns and
/// runs none of them (R510, R936). Such a call is not fallible with a failing closure it takes;
/// its iterator holds the closure, and a call that takes the iterator pulls it (R1173).
pub fn lazy(path: &[Name], ret: &Type) -> bool {
    path.first().is_some_and(|p| p == "std") && is_iter(ret)
}

/// The arguments whose failing closures a local of type `ty` bound to `rhs` holds: those of a
/// call that returns an `iter`, which keeps them to run when it is pulled, also when the call is
/// handled (`try`, at `Result[iter[T], E]`). A user function's call may also run them before it
/// returns, so it is fallible at the call as well; a std one is [`lazy`] (R1173).
pub fn held<'r>(ty: &Type, rhs: &'r Rhs) -> &'r [Arg] {
    let ok = match ty {
        Type::Named(n) if matches!(n.path.as_slice(), [p] if p == "Result") => {
            match n.args.first() {
                Some(TArg::Type(t)) => Some(t),
                _ => None,
            }
        }
        _ => None,
    };
    match rhs {
        Rhs::Call(c) if is_iter(ty) => &c.args,
        Rhs::Try(c) if ok.is_some_and(is_iter) => &c.args,
        _ => &[],
    }
}

/// The locals whose failing closure a local of type `ty` bound to `rhs` takes on: a copy's or
/// move's source, the closure an `Option` carries ([`carried`]) and the closures held by the
/// iterator a call returns ([`held`]). Such a use passes the closure into the new local; it is
/// not an escape (4.6).
pub fn sources<'r>(ty: &Type, rhs: &'r Rhs) -> Vec<&'r str> {
    match rhs {
        Rhs::Atom(Atom::Name(n, _)) => vec![n],
        Rhs::Copy(p) | Rhs::Move(p) if p.projs.is_empty() => vec![&p.root],
        _ => match carried(rhs) {
            Some(f) => vec![f],
            None => held(ty, rhs)
                .iter()
                .filter_map(|a| match a {
                    Arg::Value(_, Atom::Name(n, _), _) => Some(n.as_str()),
                    _ => None,
                })
                .collect(),
        },
    }
}
