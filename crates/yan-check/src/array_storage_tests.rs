//! The storage rule of 11.2 on Yan Core (RFC 0206 D2): a literal-sized `Array[d.., T]` and its
//! storage `List[T]` stand for each other, and two arrays of different sizes never do.

use super::check;

fn codes(body: &str) -> Vec<String> {
    let src = format!("module t\n{body}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .map(|d| d.code)
        .collect()
}

const MAKE: &str = "fn make() -> List[i64] {
    var xs: List[i64] = std.list.new[i64]()
    std.list.append[i64](inout xs, sink 1)
    std.list.append[i64](inout xs, sink 2)
    std.list.append[i64](inout xs, sink 3)
    ret xs
}
";

#[test]
fn a_list_binds_where_an_array_is_declared() {
    let got = codes(&format!(
        "{MAKE}fn f() -> Array[3, i64] {{
    let l: List[i64] = make()
    let a: Array[3, i64] = move l
    ret a
}}"
    ));
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn an_array_passes_where_a_list_is_declared() {
    let got = codes(&format!(
        "{MAKE}fn total(let xs: List[i64]) -> i64 {{
    let n: i64 = std.list.len[i64](let xs)
    ret n
}}

fn f() -> i64 {{
    let l: List[i64] = make()
    let a: Array[3, i64] = move l
    let n: i64 = std.list.len[i64](let a)
    let t: i64 = total(let a)
    ret t
}}"
    ));
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn an_array_of_other_sizes_is_rejected() {
    let got = codes(&format!(
        "{MAKE}fn first(let xs: Array[4, i64]) -> i64 {{
    ret 0
}}

fn f() -> i64 {{
    let l: List[i64] = make()
    let a: Array[3, i64] = move l
    let b: Array[4, i64] = copy a
    let r: i64 = first(let a)
    ret r
}}"
    ));
    assert_eq!(got, ["E201", "E201"]);
}

#[test]
fn the_element_type_must_agree() {
    let got = codes(&format!(
        "{MAKE}fn f() -> Array[3, f64] {{
    let l: List[i64] = make()
    let a: Array[3, f64] = move l
    ret a
}}"
    ));
    assert_eq!(got, ["E201"]);
}

#[test]
fn the_rule_reaches_no_type_argument() {
    let got = codes(&format!(
        "{MAKE}fn f() -> Option[Array[3, i64]] {{
    let l: List[i64] = make()
    let o: Option[List[i64]] = Some {{ value: l }}
    let p: Option[Array[3, i64]] = move o
    ret p
}}"
    ));
    assert_eq!(got, ["E201"]);
}
