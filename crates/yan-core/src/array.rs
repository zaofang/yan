//! A literal-sized `Array` in Yan Core (11.2, RFC 0206).
//!
//! `Array[d1, ..., dn, T]` whose axes are all literal sizes keeps its sizes in Yan Core, so every
//! identity read from a type (a group's element type, an item hash, an impl head, a reified
//! handle, a generic instance) tells `Array[3, T]` from `Array[4, T]` and from `List[T]`. Its
//! storage is the row-major `List[T]` of its elements. This module is the one place that says
//! which `Array` that is ([`literal`]), what it is stored as ([`storage`]) and when a value of
//! one may stand where the other is declared ([`storage_fits`]); every pass asks here.

use crate::ast::{Named, TArg, Type};

/// The sizes of a literal axis written as a Yan Core `Nat`: decimal digits, `_` allowed.
fn size(n: &str) -> Option<u64> {
    let digits = n.replace('_', "");
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    digits.parse().ok()
}

/// The sizes and the element type of `Array[d1, ..., dn, T]` when every axis is a literal size
/// and there is at least one: the literal-sized array of 11.2. `None` for any other type,
/// an `Array` with a size variable or a labelled axis included.
pub fn literal(n: &Named) -> Option<(Vec<u64>, &Type)> {
    if n.path.len() != 1 || n.path[0] != "Array" {
        return None;
    }
    let (TArg::Type(elem), axes) = n.args.split_last()? else {
        return None;
    };
    if axes.is_empty() {
        return None;
    }
    let dims = axes
        .iter()
        .map(|a| match a {
            TArg::Nat(k) => size(k),
            TArg::Type(_) => None,
        })
        .collect::<Option<Vec<u64>>>()?;
    Some((dims, elem))
}

/// [`literal`] of a type: the sizes and element of a literal-sized array.
pub fn literal_ty(t: &Type) -> Option<(Vec<u64>, &Type)> {
    match t {
        Type::Named(n) => literal(n),
        _ => None,
    }
}

/// `Array[d1, ..., dn, elem]`, the one Yan Core spelling of a literal-sized array: the sizes in
/// written order, in decimal.
pub fn spell(dims: &[u64], elem: Type) -> Type {
    Type::Named(Named {
        path: vec!["Array".into()],
        args: dims
            .iter()
            .map(|d| TArg::Nat(d.to_string()))
            .chain([TArg::Type(elem)])
            .collect(),
    })
}

/// The type a literal-sized array is stored as: `List[T]` of its element type `T`, row-major.
/// `None` when `t` is no literal-sized array.
pub fn storage(t: &Type) -> Option<Type> {
    let (_, elem) = literal_ty(t)?;
    Some(Type::Named(Named {
        path: vec!["List".into()],
        args: vec![TArg::Type(elem.clone())],
    }))
}

/// The element type of `List[T]`.
fn list_elem(t: &Type) -> Option<&Type> {
    match t {
        Type::Named(Named { path, args }) if path.len() == 1 && path[0] == "List" => {
            match args.as_slice() {
                [TArg::Type(e)] => Some(e),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The storage rule (RFC 0206 D2): a value of type `got` may stand where `decl` is declared when
/// one of them is a literal-sized `Array[d.., T]` and the other is its storage `List[T]`, with
/// the same `T`. Two arrays never fit each other by this rule, so `Array[3, T]` where
/// `Array[4, T]` is declared stays an error, and the rule reaches no type argument: a
/// `List[Array[3, T]]` is not a `List[List[T]]`.
pub fn storage_fits(decl: &Type, got: &Type) -> bool {
    match (literal_ty(decl), literal_ty(got)) {
        (Some((_, e)), None) => list_elem(got) == Some(e),
        (None, Some((_, e))) => list_elem(decl) == Some(e),
        _ => false,
    }
}

#[cfg(test)]
mod selftest {
    use super::*;

    fn named(n: &str, args: Vec<TArg>) -> Type {
        Type::Named(Named {
            path: vec![n.into()],
            args,
        })
    }

    fn i64() -> Type {
        named("i64", vec![])
    }

    fn nat(n: &str) -> TArg {
        TArg::Nat(n.into())
    }

    fn list(t: Type) -> Type {
        named("List", vec![TArg::Type(t)])
    }

    #[test]
    fn a_literal_array_has_its_sizes_and_its_element() {
        let a = spell(&[2, 3], i64());
        assert_eq!(crate::type_text(&a), "Array[2, 3, i64]");
        assert_eq!(literal_ty(&a), Some((vec![2, 3], &i64())));
        let underscored = named("Array", vec![nat("1_000"), TArg::Type(i64())]);
        assert_eq!(literal_ty(&underscored).map(|(d, _)| d), Some(vec![1000]));
    }

    #[test]
    fn a_size_variable_or_a_label_is_no_literal_array() {
        let var = named("Array", vec![nat("n"), TArg::Type(i64())]);
        assert_eq!(literal_ty(&var), None);
        let labelled = named(
            "Array",
            vec![TArg::Type(named("Str", vec![])), TArg::Type(i64())],
        );
        assert_eq!(literal_ty(&labelled), None);
        assert_eq!(literal_ty(&named("Array", vec![TArg::Type(i64())])), None);
        assert_eq!(literal_ty(&list(i64())), None);
        assert_eq!(storage(&var), None);
    }

    #[test]
    fn a_printed_array_reads_back() {
        let a = spell(&[2, 3], list(i64()));
        assert_eq!(crate::parse_type(&crate::type_text(&a)), Ok(a));
        assert!(crate::parse_type("List[i64] x").is_err());
    }

    #[test]
    fn storage_is_the_list_of_the_element() {
        assert_eq!(storage(&spell(&[2, 3], i64())), Some(list(i64())));
    }

    #[test]
    fn an_array_and_its_storage_fit_each_other_and_nothing_else() {
        let a3 = spell(&[3], i64());
        let a4 = spell(&[4], i64());
        assert!(storage_fits(&a3, &list(i64())));
        assert!(storage_fits(&list(i64()), &a3));
        assert!(!storage_fits(&a3, &a4));
        assert!(!storage_fits(&a3, &a3), "equal types are equal, not fitted");
        assert!(!storage_fits(&a3, &list(named("f64", vec![]))));
        assert!(!storage_fits(&list(a3.clone()), &list(list(i64()))));
    }
}
