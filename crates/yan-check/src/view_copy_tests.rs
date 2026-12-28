//! `copy v` of a view is the owned value it shows (4.2, #4321): a `View[T]` gives `List[T]`, a
//! `StrView` gives `Str`, whether the view is a local or a field. A copy of a `MutView` is a
//! `MutView` that writes where the original does (R1542), and a view copied as a value of a type
//! parameter is that type, and copies where it points (R1534).

use crate::check;

fn diags(src: &str) -> Vec<(String, u32, String)> {
    let src = format!("module t\n{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(d.is_empty(), "{d:?}");
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line, d.message))
        .collect()
}

fn codes(src: &str) -> Vec<(String, u32)> {
    diags(src).into_iter().map(|(c, l, _)| (c, l)).collect()
}

#[test]
fn a_copy_of_a_view_is_the_owned_value() {
    let src = "record Holder { v: View[Str], n: i64 }
fn f(let v: View[Str], let m: MutView[i64], let s: StrView, let h: Holder) -> i64 {
    let a: List[Str] = copy v
    let b: MutView[i64] = copy m
    let c: Str = copy s
    let d: List[Str] = copy h.v
    ret 0
}
";
    assert_eq!(codes(src), []);
}

#[test]
fn a_copy_of_a_view_is_not_a_view() {
    let src = "fn f(let v: View[i64], let s: StrView) -> i64 {
    let a: View[i64] = copy v
    let b: StrView = copy s
    ret 0
}
";
    assert_eq!(codes(src), [("E201".into(), 3), ("E201".into(), 4)]);
    let src = "fn f(let m: MutView[i64]) -> i64 {
    let a: List[i64] = copy m
    ret 0
}
";
    assert_eq!(codes(src), [("E201".into(), 3)]);
}

#[test]
fn a_type_parameter_copied_at_a_view_keeps_its_type() {
    let src = "fn dup[T: Type](let x: T) -> T {
    let y: T = copy x
    ret y
}
fn f(let v: View[i64]) -> i64 {
    let w: View[i64] = dup[View[i64]](let v)
    ret 0
}
";
    assert_eq!(codes(src), []);
}

#[test]
fn a_copy_of_a_view_of_linear_values_says_it_copies_each() {
    let src = "@linear
record Handle { fd: i64 }
fn f(let v: View[Handle]) -> i64 {
    let ys: List[Handle] = copy v
    ret 0
}
";
    let d = diags(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!((d[0].0.as_str(), d[0].1), ("E428", 5));
    assert!(
        d[0].2.contains("is a view of `@linear` values"),
        "{}",
        d[0].2
    );
}

#[test]
fn a_declared_view_record_is_copied_as_itself() {
    let src = "record View { n: i64 }
fn f(let v: View) -> i64 {
    let w: View = copy v
    ret 0
}
";
    assert_eq!(codes(src), []);
}
