//! The types of the names a pattern binds, from the type of the value it matches. A trait
//! method dispatches on the declared type of its first argument, so the passes that resolve
//! one statically (instantiating generic impls, the interpreter) follow pattern bindings here.

use crate::ast::*;
use crate::subst;

/// Calls `out` with each name `p` binds and its type, when the matched value has type `t`.
pub fn bind(m: &Module, p: &Pat, t: &Type, out: &mut dyn FnMut(&Name, &Type)) {
    match (p, t) {
        (Pat::Bind(n), _) => out(n, t),
        (Pat::Tuple(ps), Type::Tuple(ts)) => {
            ps.iter().zip(ts).for_each(|(p, t)| bind(m, p, t, out))
        }
        (Pat::Or(ps), _) => ps.iter().for_each(|p| bind(m, p, t, out)),
        (Pat::Slice { elems, rest }, Type::Named(n)) => {
            if let Some(TArg::Type(e)) = n.args.first() {
                elems.iter().for_each(|p| bind(m, p, e, out));
            }
            if let Some(Some(r)) = rest {
                out(r, t);
            }
        }
        (
            Pat::Ctor {
                path,
                fields: Some((fs, _)),
            },
            Type::Named(n),
        ) => {
            let ctor = path.last().expect("paths are non-empty");
            for (f, sub) in fs {
                if let Some(ft) = field(m, n, ctor, f) {
                    bind(m, sub, &ft, out);
                }
            }
        }
        _ => {}
    }
}

/// The type of field `f` of constructor `ctor` in a value of type `n`.
fn field(m: &Module, n: &Named, ctor: &str, f: &str) -> Option<Type> {
    let head = n.path.last()?;
    let arg = |k: usize| match n.args.get(k) {
        Some(TArg::Type(t)) => Some(t.clone()),
        _ => None,
    };
    match (head.as_str(), ctor, f) {
        ("Option", "Some", "value") | ("Result", "Ok", "value") => return arg(0),
        ("Result", "Err", "error") => return arg(1),
        _ => {}
    }
    let (tparams, fields) = m.items.iter().find_map(|it| match &it.kind {
        ItemKind::Record(r) if r.path.last() == Some(head) => Some((&r.tparams, &r.fields)),
        ItemKind::Sum(s) if s.path.last() == Some(head) => {
            let v = s.variants.iter().find(|v| v.name == ctor)?;
            Some((&s.tparams, v.fields.as_ref()?))
        }
        _ => None,
    })?;
    let field = fields.iter().find(|x| x.name == f)?;
    Some(subst::apply(&field.ty, tparams, &n.args))
}
