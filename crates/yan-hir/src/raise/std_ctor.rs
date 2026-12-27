//! The std classes whose constructor Yan Agent writes with its type argument, `Once[int]()`,
//! `Mutex[int](0)`, `Atomic[int](5)` and `Lazy[int](f)` (6.3): the only spelling that reaches
//! the constructor, since the bare name is no function and the module path no value (#2808).
//! Yan Core keeps the type argument on the call, so the call prints as written.

use super::*;
use yan_names::{Surface, type_row};

/// The constructor calls of std classes, by module, that print as `Class[T](..)`.
const CTORS: [(&str, &str); 4] = [
    ("sync.once", "Once"),
    ("sync.lazy", "Lazy"),
    ("sync.mutex", "Mutex"),
    ("sync.atomic", "Atomic"),
];

impl Fold<'_> {
    /// `c`, the call of `module.f`, as `f[T](..)` when it constructs one of the classes of
    /// `CTORS` with a type argument Yan Agent can write there.
    pub(super) fn std_ctor(&mut self, c: &y::Call, module: &str, f: &str) -> R<Option<Expr>> {
        if !CTORS.contains(&(module, f)) {
            return Ok(None);
        }
        let [y::TArg::Type(t)] = c.targs.as_slice() else {
            return Ok(None);
        };
        let Some(t) = type_expr(t) else {
            return Ok(None);
        };
        let args = self.std_args(c, &format!("std.{module}.{f}"), 0)?;
        let callee = e(ExprKind::Index(Box::new(name(f)), Box::new(t)));
        Ok(Some(call(callee, args)))
    }
}

/// Yan Core type `t` as the type argument of an expression, in Yan Agent's names: a name, or a
/// name with arguments. A tuple, a callable, an optional and a natural argument have no such
/// spelling here.
fn type_expr(t: &y::Type) -> Option<Expr> {
    let y::Type::Named(n) = t else {
        return None;
    };
    let args = (n.args.iter())
        .map(|a| match a {
            y::TArg::Type(t) => type_expr(t),
            y::TArg::Nat(_) => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let written = yan_core::std_copy::written(&n.path);
    let head = match written.as_slice() {
        [p] if p == "Option" || p == "Unit" => return None,
        [p] => match type_row(p, Surface::Yir).filter(|r| r.arity == args.len()) {
            Some(r) => name(r.yag),
            None => name(p),
        },
        [] => return None,
        p => path_expr(p),
    };
    Some(match args.len() {
        0 => head,
        1 => e(ExprKind::Index(
            Box::new(head),
            Box::new(args.into_iter().next().expect("one")),
        )),
        _ => e(ExprKind::Index(
            Box::new(head),
            Box::new(e(ExprKind::Tuple(args))),
        )),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(p: &str, args: Vec<y::Type>) -> y::Type {
        y::Type::Named(y::Named {
            path: vec![p.into()],
            args: args.into_iter().map(y::TArg::Type).collect(),
        })
    }

    #[test]
    fn core_types_print_in_yan_agent_names() {
        let t = type_expr(&named("List", vec![named("i64", vec![])])).expect("spelled");
        let ExprKind::Index(h, a) = &t.kind else {
            panic!("an index: {t:?}")
        };
        assert!(matches!(&h.kind, ExprKind::Name(n) if n == "list"));
        assert!(matches!(&a.kind, ExprKind::Name(n) if n == "int"));
        assert!(type_expr(&named("Option", vec![named("i64", vec![])])).is_none());
        assert!(type_expr(&y::Type::Tuple(vec![named("i64", vec![])])).is_none());
    }
}
