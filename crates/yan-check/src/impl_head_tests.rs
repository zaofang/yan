//! The head of an impl with type parameters in Yan Core as in the surfaces (#4593): its for-type
//! is a record, sum or newtype of the module in which every parameter appears (R1228). A bare
//! parameter, any other for-type, and a parameter the for-type does not name (one only in the
//! trait arguments, a bound or an associated type among them) are each E299 at the impl, which
//! is then compared with nothing more.

use crate::check;

/// `(code, line, column, message)` of each E220, E298 and E299 in `src`.
fn found(src: &str) -> Vec<(String, u32, u32, String)> {
    let (m, d) = yan_core::parse("t.yir", src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    (check("t.yir", src, &m.unwrap()).into_iter())
        .filter(|d| ["E220", "E298", "E299"].contains(&d.code.as_str()))
        .map(|d| (d.code, d.span.line, d.span.col, d.message))
        .collect()
}

/// Every diagnostic of `src`, for the programs that check clean.
fn all(src: &str) -> Vec<String> {
    let (m, d) = yan_core::parse("t.yir", src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    (check("t.yir", src, &m.unwrap()).into_iter())
        .map(|d| d.render_line(None))
        .collect()
}

const DECLS: &str = "module t
record P { x: i64 }
record Box[T: Type] { item: T }
record Pair[A: Type, B: Type] { a: A, b: B }
record V[n: Nat] { k: i64 }
sum Maybe[T: Type] { Just { v: T }, Nothing }
newtype Wrap[T: Type] = List[T]
trait Tr {
    fn a(let self: Self) -> i64
}
trait Conv[A: Type] {
    fn conv(let self: Self) -> i64
}
trait Out {
    type O
    fn o(let self: Self) -> i64
}
";

/// The impl `head { body }` after `DECLS` (which ends on line 17), so the impl is on line 18.
fn with(head: &str, body: &str) -> String {
    format!("{DECLS}{head} {{\n{body}}}\n")
}

/// The one method `name` of an impl for `ty`.
fn method(name: &str, ty: &str) -> String {
    format!("    fn {name}(let self: {ty}) -> i64 {{\n        ret 1\n    }}\n")
}

fn e299(msg: &str) -> Vec<(String, u32, u32, String)> {
    vec![("E299".to_owned(), 18, 1, msg.to_owned())]
}

#[test]
fn a_parameter_the_for_type_does_not_name_is_e299() {
    let src = with("impl[T: Type] Tr for P", &method("a", "P"));
    assert_eq!(
        found(&src),
        e299("the parameter `T` does not appear in `P`")
    );
    // The first parameter that does not appear is named, here the second.
    let src = with(
        "impl[T: Type, U: Type] Tr for Box[T]",
        &method("a", "Box[T]"),
    );
    assert_eq!(
        found(&src),
        e299("the parameter `U` does not appear in `Box[T]`")
    );
}

#[test]
fn a_bare_parameter_is_e299() {
    let src = with("impl[T: Type] Tr for T", &method("a", "T"));
    assert_eq!(
        found(&src),
        e299(
            "an impl for the bare parameter `T` is not supported: the for-type of an impl with \
             parameters is a record, sum or newtype"
        )
    );
}

#[test]
fn a_for_type_that_is_no_record_sum_or_newtype_of_the_module_is_e299() {
    for (ty, text) in [
        ("List[T]", "List[T]"),
        ("Option[T]", "Option[T]"),
        ("Fn(let T) -> i64", "Fn(let T) -> i64"),
    ] {
        let src = with(&format!("impl[T: Type] Tr for {ty}"), &method("a", ty));
        let msg = format!(
            "`{text}` is not a record, sum or newtype: an impl with parameters needs one as its \
             for-type"
        );
        assert_eq!(found(&src), e299(&msg), "{ty}");
    }
}

#[test]
fn a_parameter_only_in_the_trait_arguments_a_bound_or_an_associated_type_is_e299() {
    let src = with("impl[T: Type] Conv[T] for P", &method("conv", "P"));
    assert_eq!(
        found(&src),
        e299("the parameter `T` does not appear in `P`")
    );
    let src = with(
        "impl[T: Type, U: Type is Conv[T]] Tr for Box[U]",
        &method("a", "Box[U]"),
    );
    assert_eq!(
        found(&src),
        e299("the parameter `T` does not appear in `Box[U]`")
    );
    let body = format!("    type O = T\n{}", method("o", "P"));
    let src = with("impl[T: Type] Out for P", &body);
    assert_eq!(
        found(&src),
        e299("the parameter `T` does not appear in `P`")
    );
}

#[test]
fn an_impl_refused_for_its_head_is_compared_with_nothing_more() {
    // No E298 for its missing method, and no E220 with the impl after it.
    let src = format!(
        "{}impl Tr for P {{\n{}}}\n",
        with("impl[T: Type] Tr for T", ""),
        method("a", "P")
    );
    assert_eq!(
        found(&src),
        e299(
            "an impl for the bare parameter `T` is not supported: the for-type of an impl with \
             parameters is a record, sum or newtype"
        )
    );
}

#[test]
fn impls_whose_for_type_names_every_parameter_check_clean() {
    for (head, ty) in [
        ("impl[T: Type] Tr for Box[T]", "Box[T]"),
        ("impl[T: Type] Tr for Box[Box[T]]", "Box[Box[T]]"),
        (
            "impl[T: Type, U: Type] Tr for Pair[T, List[U]]",
            "Pair[T, List[U]]",
        ),
        (
            "impl[T: Type] Tr for Pair[i64, Maybe[T]]",
            "Pair[i64, Maybe[T]]",
        ),
        (
            "impl[T: Type] Tr for Box[Fn(let T) -> i64]",
            "Box[Fn(let T) -> i64]",
        ),
        ("impl[T: Type] Tr for Maybe[T]", "Maybe[T]"),
        ("impl[T: Type] Tr for Wrap[T]", "Wrap[T]"),
        ("impl[n: Nat] Tr for V[n]", "V[n]"),
    ] {
        let src = with(head, &method("a", ty));
        assert_eq!(all(&src), Vec::<String>::new(), "{head}");
    }
    // A parameter in the for-type may also stand in the trait arguments and associated types.
    let src = with(
        "impl[T: Type] Conv[T] for Box[T]",
        &method("conv", "Box[T]"),
    );
    assert_eq!(all(&src), Vec::<String>::new());
    let body = format!("    type O = T\n{}", method("o", "Box[T]"));
    let src = with("impl[T: Type] Out for Box[T]", &body);
    assert_eq!(all(&src), Vec::<String>::new());
    // And in a bound of another parameter.
    let src = with(
        "impl[T: Type, U: Type is Conv[T]] Tr for Pair[T, U]",
        &method("a", "Pair[T, U]"),
    );
    assert_eq!(all(&src), Vec::<String>::new());
}
