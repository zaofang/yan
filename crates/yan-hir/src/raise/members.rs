//! Traits and impls of Yan Core (10.4): their methods are raised one at a time, without marks,
//! because a method has no name-table entry of its own.

use std::collections::HashMap;

use yan_core::ast as y;
use yan_surface::TriviaTable;

use super::{Marks, R, Std, bound, func, last, no, tparams, ty};
use crate::{Impl, ItemKind, Trait, Vis};

fn method(f: &y::FnDef, std: &dyn Std, fns: &HashMap<String, Vec<String>>) -> R<crate::FuncDef> {
    let trivia = TriviaTable::default();
    let it = y::Item {
        attrs: Vec::new(),
        kind: y::ItemKind::Fn(f.clone()),
        span: f.name_span,
    };
    func(f, std, &Marks::new(&trivia, String::new(), &it, fns))
}

pub(super) fn raise(
    kind: &y::ItemKind,
    std: &dyn Std,
    fns: &HashMap<String, Vec<String>>,
) -> R<(Vis, ItemKind)> {
    let all = |xs: &[y::FnDef]| {
        xs.iter()
            .map(|f| Ok((Vec::new(), method(f, std, fns)?)))
            .collect::<R<Vec<_>>>()
    };
    Ok(match kind {
        y::ItemKind::Trait(t) => (
            t.vis,
            ItemKind::Trait(Trait {
                name: last(&t.path),
                tparams: tparams(&t.tparams)?,
                supers: t.supers.iter().map(bound).collect::<R<_>>()?,
                doc: None,
                assoc: t.assoc.clone(),
                sigs: all(&t.sigs)?,
                derived: t.derived.as_deref().map(all).transpose()?,
            }),
        ),
        y::ItemKind::Impl(i) => {
            if i.is_unsafe {
                return no("unsafe impls");
            }
            let args = i
                .trait_
                .args
                .iter()
                .map(|a| match a {
                    y::TArg::Type(t) => ty(t),
                    y::TArg::Nat(_) => no("a natural argument of a trait"),
                })
                .collect::<R<Vec<_>>>()?;
            (
                Vis::Private,
                ItemKind::Impl(Impl {
                    tparams: tparams(&i.tparams)?,
                    trait_: i.trait_.path.clone(),
                    args,
                    for_ty: ty(&i.for_ty)?,
                    assoc: i
                        .assoc
                        .iter()
                        .map(|(n, t)| Ok((n.clone(), ty(t)?)))
                        .collect::<R<_>>()?,
                    fns: all(&i.fns)?,
                    subs: Vec::new(),
                    header: false,
                }),
            )
        }
        _ => unreachable!("only traits and impls"),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    struct NoStd;
    impl Std for NoStd {
        fn inserted(&self, _: &str) -> bool {
            false
        }
        fn type_module(&self, _: &str) -> Option<String> {
            None
        }
        fn params(&self, _: &str) -> Option<Vec<super::super::StdParam>> {
            None
        }
        fn returns_value(&self, _: &str) -> bool {
            false
        }
    }

    #[test]
    fn traits_and_impls_raise_with_their_derived_block() {
        let src = "module m\n\nrecord P { x: i64 }\n\ntrait Sum {\n    fn sum(let self: Self) -> i64\n    derived {\n        fn sum(let self: Self) -> i64 {\n            ret 0\n        }\n    }\n}\n\nimpl Sum for P {\n    fn sum(let self: P) -> i64 {\n        ret 1\n    }\n}\n";
        let (m, d) = yan_core::parse("m.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let h = super::super::raise(&m.expect("parses"), &TriviaTable::default(), &NoStd)
            .expect("raises")
            .module;
        let t = h
            .items
            .iter()
            .find_map(|i| match &i.kind {
                ItemKind::Trait(t) => Some(t),
                _ => None,
            })
            .expect("trait");
        assert_eq!(t.sigs.len(), 1);
        assert_eq!(t.derived.as_ref().map(Vec::len), Some(1));
        assert!(
            h.items
                .iter()
                .any(|i| matches!(&i.kind, ItemKind::Impl(i) if i.fns.len() == 1))
        );
    }
}
