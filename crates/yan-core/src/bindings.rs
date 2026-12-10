//! The types of the names a pattern binds, from the type of the value it matches. A trait
//! method dispatches on the declared type of its first argument, so the passes that resolve
//! one statically (instantiating generic impls, the interpreter) follow pattern bindings here.

use crate::ast::*;
use crate::subst;

/// Calls `out` with each name `p` binds and its type, when the matched value has type `t`.
pub fn bind(m: &Module, p: &Pat, t: &Type, out: &mut dyn FnMut(&Name, &Type)) {
    match (p, t) {
        // A variant without fields is written as a name, but binds nothing.
        (Pat::Bind(n), Type::Named(sum)) if is_unit(m, sum, n) => {}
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

/// Whether `name` is a variant without fields of the sum type `n`.
fn is_unit(m: &Module, n: &Named, name: &str) -> bool {
    let Some(head) = n.path.last() else {
        return false;
    };
    let mut items = crate::prelude::items().iter().chain(&m.items);
    items.any(|it| match &it.kind {
        ItemKind::Sum(s) if s.path.last() == Some(head) => (s.variants.iter())
            .any(|v| v.name == name && v.fields.as_deref().is_none_or(<[Field]>::is_empty)),
        _ => false,
    })
}

/// The type of field `f` of constructor `ctor` in a value of type `n`.
fn field(m: &Module, n: &Named, ctor: &str, f: &str) -> Option<Type> {
    let head = n.path.last()?;
    let mut items = crate::prelude::items().iter().chain(&m.items);
    let (tparams, fields) = items.find_map(|it| match &it.kind {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_variant_without_fields_binds_nothing() {
        let (m, d) = crate::parse(
            "t.yir",
            "module t\nsum S { A, B { x: i64 } }\nfn f() -> Unit {\n    ret ()\n}\n",
        );
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let s = Type::Named(Named {
            path: vec!["S".into()],
            args: Vec::new(),
        });
        let names = |p: &Pat| {
            let mut out = Vec::new();
            bind(&m, p, &s, &mut |n, _| out.push(n.clone()));
            out
        };
        assert!(names(&Pat::Bind("A".into())).is_empty());
        assert_eq!(names(&Pat::Bind("a".into())), ["a"]);
        // `B` has a field, so a name `B` is a binder.
        assert_eq!(names(&Pat::Bind("B".into())), ["B"]);
    }
}
