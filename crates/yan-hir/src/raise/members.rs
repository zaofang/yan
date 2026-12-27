//! Traits and impls of Yan Core (10.4): their methods are raised one at a time, with the marks
//! of the trait or impl item, under which function `f` is walked at the prefix `[3, f]` (16.5).

use yan_core::ast as y;

use super::{Marks, R, Std, bound, func, last, no, tparams, ty};
use crate::{Impl, ItemKind, Trait, Vis};

pub(super) fn raise(kind: &y::ItemKind, std: &dyn Std, marks: &Marks) -> R<(Vis, ItemKind)> {
    // Each method raises from its own node: the marks are found by node (16.5).
    // A written method's decorators are marks on the item (#2808); a `derived` block has none.
    let all = |xs: &mut dyn Iterator<Item = &y::FnDef>, written: bool| {
        xs.map(|f| {
            let decs = if written {
                super::decorated::method(marks, &f.path.join("."))
            } else {
                Vec::new()
            };
            Ok((decs, func(f, std, marks)?))
        })
        .collect::<R<Vec<_>>>()
    };
    Ok(match kind {
        y::ItemKind::Trait(t) => (
            t.vis,
            ItemKind::Trait(Trait {
                unsafe_: t.is_unsafe,
                name: last(&t.path),
                tparams: tparams(&t.tparams)?,
                supers: t.supers.iter().map(bound).collect::<R<_>>()?,
                doc: None,
                assoc: t.assoc.clone(),
                sigs: all(&mut t.sigs.iter(), true)?,
                derived: (t.derived.as_deref())
                    .map(|d| all(&mut d.iter(), false))
                    .transpose()?,
            }),
        ),
        y::ItemKind::Impl(i) => {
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
                    unsafe_: i.is_unsafe,
                    tparams: tparams(&i.tparams)?,
                    trait_: i.trait_.path.clone(),
                    args,
                    for_ty: ty(&i.for_ty)?,
                    assoc: i
                        .assoc
                        .iter()
                        .map(|(n, t)| Ok((n.clone(), ty(t)?)))
                        .collect::<R<_>>()?,
                    fns: {
                        // A default body prints once, in its trait (#2808).
                        let completed = marks.completed(i);
                        all(
                            &mut (i.fns.iter()).filter(|f| !completed.contains(&f.path.join("."))),
                            true,
                        )?
                    },
                    subs: Vec::new(),
                }),
            )
        }
        _ => unreachable!("only traits and impls"),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use yan_surface::TriviaTable;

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
        fn bounds(&self, _: &str) -> Vec<Vec<String>> {
            Vec::new()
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
