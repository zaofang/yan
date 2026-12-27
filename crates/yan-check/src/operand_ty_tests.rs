//! An `if` or `comptime if` condition is a `bool` (RFC 0230 D1), each pattern of a `match` is
//! of its scrutinee's type (D2), and an index into a `List`, `View`, `MutView`, `Deque` or
//! `Array` is an `i64` (D3): E201 otherwise (#4416). A `let` pattern is of its declared type, an
//! index into a `Bytes` or `ByteArray` is an `i64`, and an index into a type Yan Core does not
//! index is E201 (RFC 0231, #4420).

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
sum Shape { Circle { r: i64 }, Dot }
sum Other { Dot2 }
";

/// `DECLS`, then `f` with `params` and `body` from line 6.
fn f_with(params: &str, body: &str) -> String {
    format!("{DECLS}fn f({params}) -> i64 {{\n{body}    ret 0\n}}\n")
}

#[test]
fn a_condition_is_a_bool() {
    let body = "    if s { ret 1 }\n    if n { ret 2 }\n    if 0 { ret 3 }\n    if b { ret 4 }\n    if true { ret 5 }\n";
    let src = f_with("let s: Str, let n: i64, let b: bool", body);
    assert_eq!(codes(&src), e201(&[6, 7, 8]));
}

#[test]
fn a_comptime_condition_is_a_bool() {
    let body = "    comptime if k { ret 1 }\n    comptime if b { ret 2 }\n";
    let src = f_with("comptime let k: i64, comptime let b: bool", body);
    assert_eq!(codes(&src), e201(&[6]));
}

#[test]
fn a_refined_bool_is_a_condition() {
    let src = f_with(
        "let c: {v: bool | eq_bool(let v, let true)}",
        "    if c { ret 1 }\n",
    );
    assert_eq!(codes(&src), e201(&[]));
}

#[test]
fn a_pattern_names_a_constructor_of_the_scrutinee_type() {
    let body = "    match s {\n        Dot2 => { ret 1 }\n        P { n: n } => { ret n }\n        Circle { r: r } => { ret r }\n        _ => { ret 0 }\n    }\n";
    let src = f_with("let s: Shape", body);
    assert_eq!(codes(&src), e201(&[6, 6]));
}

#[test]
fn a_literal_pattern_has_the_scrutinee_type() {
    let body = "    match n {\n        \"a\" => { ret 1 }\n        1 ..= 3 => { ret 2 }\n        _ => { ret 0 }\n    }\n";
    let src = f_with("let n: i64", body);
    assert_eq!(codes(&src), e201(&[6]));
}

#[test]
fn a_field_pattern_has_the_field_type() {
    let body =
        "    match s {\n        Circle { r: \"x\" } => { ret 1 }\n        _ => { ret 0 }\n    }\n";
    let src = f_with("let s: Shape", body);
    assert_eq!(codes(&src), e201(&[6]));
}

#[test]
fn a_tuple_pattern_has_the_tuple_arity() {
    let body = "    match t {\n        (a, b, c) => { ret a }\n        (1, _) => { ret 1 }\n        _ => { ret 0 }\n    }\n";
    let src = f_with("let t: Tuple(i64, i64)", body);
    assert_eq!(codes(&src), e201(&[6]));
}

#[test]
fn a_generic_scrutinee_takes_any_pattern() {
    let src = "fn f[T: Type](let x: T) -> i64 {\n    match x {\n        1 => { ret 1 }\n        _ => { ret 0 }\n    }\n}\n";
    assert_eq!(codes(src), e201(&[]));
}

#[test]
fn an_index_is_an_i64() {
    let body = "    let a: i64 = xs[s]\n    let b: i64 = xs[i]\n    let c: i64 = xs[0]\n    let d: i64 = xs[w]\n";
    let src = f_with(
        "let xs: List[i64], let s: Str, let i: i64, let w: i32",
        body,
    );
    assert_eq!(codes(&src), e201(&[6, 9]));
}

#[test]
fn an_assigned_element_is_indexed_by_an_i64() {
    let src = f_with("inout xs: List[i64], let s: Str", "    xs[s] = 1\n");
    assert_eq!(codes(&src), e201(&[6]));
}

#[test]
fn a_let_pattern_has_the_declared_type() {
    let body = "    let (a, b): Tuple(i64, i64, i64) = t\n    let (c, d, e, g): Tuple(i64, i64, i64) = t\n    let (h, k, m): Tuple(i64, i64, i64) = t\n    let (n, \"z\", _): Tuple(i64, i64, i64) = t\n    var (o, q, _): Tuple(i64, i64, i64) = t\n";
    let src = f_with("let t: Tuple(i64, i64, i64)", body);
    assert_eq!(codes(&src), e201(&[6, 7, 9]));
}

#[test]
fn a_let_constructor_pattern_names_the_declared_type() {
    let body = "    let P { n: a }: P = p\n    let P { n: b }: Shape = s\n    let x: i64 = a\n";
    let src = f_with("let p: P, let s: Shape", body);
    assert_eq!(codes(&src), e201(&[7]));
}

#[test]
fn a_bytes_index_is_an_i64() {
    let body = "    let a: u8 = b[i]\n    let c: u8 = b[s]\n    let d: u8 = ba[w]\n    ba[s] = 1\n    ba[i] = 2\n    let e: i64 = b[i]\n";
    let src = f_with(
        "let b: Bytes, inout ba: ByteArray, let s: Str, let i: i64, let w: i32",
        body,
    );
    assert_eq!(codes(&src), e201(&[7, 8, 9, 11]));
}

#[test]
fn an_index_into_a_type_core_does_not_index_is_e201() {
    let body = "    let a: i64 = s[i]\n    let b: i64 = n[i]\n    let c: i64 = t[i]\n    let d: i64 = p[i]\n    let e: i64 = m[i]\n    let g: i64 = o[i]\n";
    let src = f_with(
        "let s: Str, let n: i64, let t: Tuple(i64, i64), let p: P, let m: Map[i64, i64], let o: Option[i64], let i: i64",
        body,
    );
    assert_eq!(codes(&src), e201(&[6, 7, 8, 9, 10, 11]));
}

#[test]
fn an_index_into_a_type_parameter_is_not_checked() {
    let src = "fn f[T: Type](let x: T, let i: i64) -> i64 {\n    let a: i64 = x[i]\n    ret a\n}\n";
    assert_eq!(codes(src), e201(&[]));
}
