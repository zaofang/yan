//! Each field of a record or variant constructor and each element of a tuple fits its declared
//! type, at the type arguments of the type the constructor is bound at, by the comparison a
//! binding's value meets (`Cx::fits`, `fn_fits`): E201 at the part that does not (#4401). A
//! refinement erases at the top (R1264) and a tuple is compared element by element.

use crate::check;

fn codes(src: &str) -> Vec<(String, u32)> {
    let src = format!("module t\n{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line))
        .collect()
}

fn e201(lines: &[u32]) -> Vec<(String, u32)> {
    lines.iter().map(|l| ("E201".to_owned(), *l)).collect()
}

const DECLS: &str = "record P { n: i64 }
record Q { p: P }
record Box[T: Type] { v: T }
sum Shape { Circle { r: i64 }, Dot }
sum Opt[T: Type] { Has { value: T }, Empty }
";

/// `DECLS`, then `main` with `body` from line 8.
fn main_with(body: &str) -> String {
    format!("{DECLS}fn main() -> i64 {{\n{body}    ret 0\n}}\n")
}

#[test]
fn a_record_field_takes_a_value_of_its_type() {
    let src = main_with(
        "    let p: P = P { n: \"x\" }\n    let s: Str = \"y\"\n    let q: P = P { n: s }\n",
    );
    assert_eq!(codes(&src), e201(&[8, 10]));
}

#[test]
fn a_variant_payload_takes_a_value_of_its_type() {
    let src = main_with("    let s: Shape = Circle { r: \"x\" }\n");
    assert_eq!(codes(&src), e201(&[8]));
}

#[test]
fn a_generic_record_field_is_typed_at_the_declared_arguments() {
    let src = main_with(
        "    let b: Box[i64] = Box { v: \"x\" }\n    let o: Opt[i64] = Has { value: \"y\" }\n",
    );
    assert_eq!(codes(&src), e201(&[8, 9]));
}

#[test]
fn an_option_payload_is_typed_at_its_argument() {
    let src = main_with("    let s: Str = \"x\"\n    let o: Option[i64] = Some { value: s }\n");
    assert_eq!(codes(&src), e201(&[9]));
}

#[test]
fn a_nested_record_field_takes_the_record() {
    let src = main_with("    let s: Str = \"x\"\n    let q: Q = Q { p: s }\n");
    assert_eq!(codes(&src), e201(&[9]));
}

#[test]
fn a_tuple_element_takes_a_value_of_its_type() {
    let src = main_with("    let s: Str = \"x\"\n    let t: Tuple(i64, Str) = (s, 1)\n");
    assert_eq!(codes(&src), e201(&[9, 9]));
}

#[test]
fn a_function_element_of_a_tuple_is_compared_as_at_a_binding() {
    let src = format!(
        "fn g(let x: Str) -> Unit {{\n    ret ()\n}}\n{}",
        main_with("    let t: Tuple(Fn(let i64) -> Unit, i64) = (g, 1)\n")
    );
    assert_eq!(codes(&src), e201(&[11]));
}

#[test]
fn a_tuple_field_takes_a_tuple_and_a_refined_one_its_base() {
    let src = "record T { t: Tuple(i64, i64), n: {v: i64 | gt_i64(let v, let 0)} }
fn main() -> i64 {
    let s: Str = \"x\"
    let a: T = T { t: s, n: 1 }
    let u: Tuple(i64, i64) = (1, 2)
    let w: Str = \"y\"
    let b: T = T { t: u, n: w }
    ret 0
}
";
    assert_eq!(codes(src), e201(&[5, 8]));
}

#[test]
fn an_assignment_of_a_constructor_compares_its_parts() {
    let src =
        main_with("    var p: P = P { n: 1 }\n    p = P { n: \"x\" }\n    let k: i64 = copy p.n\n");
    assert_eq!(codes(&src), e201(&[9]));
}

#[test]
fn parts_of_their_declared_types_are_accepted() {
    let src = main_with(
        "    let p: P = P { n: 1 }
    let q: Q = Q { p: p }
    let b: Box[Str] = Box { v: \"x\" }
    let c: Box[i64] = Box[i64] { v: 2 }
    let o: Opt[i64] = Has { value: 3 }
    let e: Opt[i64] = Empty
    let s: Shape = Circle { r: 4 }
    let t: Tuple(i64, Str) = (5, \"y\")
    let u: Tuple(Tuple(i64, Str), i64) = (t, 6)
    let k: i64 = copy q.p.n
",
    );
    assert_eq!(codes(&src), []);
}

#[test]
fn a_generic_body_builds_at_its_own_parameters() {
    let src = "record Box[T: Type] { v: T }
fn wrap[T: Type](sink x: T) -> Box[T] {
    let b: Box[T] = Box { v: x }
    ret b
}
fn pair[T: Type](sink x: T) -> Tuple(T, i64) {
    let t: Tuple(T, i64) = (x, 1)
    ret t
}
";
    assert_eq!(codes(src), []);
}
