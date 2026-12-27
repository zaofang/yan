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

#[test]
fn a_tuple_of_another_arity_or_at_another_type_is_compared_whole() {
    let src = main_with(
        "    let t: Tuple(i64, i64) = (1, 2, 3)
    let u: i64 = (1, 2)
    let s: Str = \"x\"
    let v: Tuple(Tuple(i64, i64), i64) = (s, 1)
    let w: Tuple(i64, i64) = (1, 2)
    let x: Tuple(Tuple(i64, i64), i64) = (w, 3)
",
    );
    assert_eq!(codes(&src), e201(&[8, 9, 11]));
}

#[test]
fn written_type_arguments_are_compared_with_the_declared_ones() {
    let src = main_with(
        "    let b: Box[i64] = Box[Str] { v: \"w\" }
    let o: Opt[i64] = Has[Str] { value: \"x\" }
    let c: Box[Str] = Box[Str] { v: \"y\" }
    let d: Box[Str] = Box[Str] { v: 1 }
",
    );
    assert_eq!(codes(&src), e201(&[8, 9, 11]));
}

#[test]
fn a_generic_variant_is_of_its_own_sum() {
    let src = main_with(
        "    let x: Shape = Has { value: 1 }
    let b: P = Box { v: 2 }
    let o: Opt[Str] = Has { value: \"z\" }
",
    );
    assert_eq!(codes(&src), e201(&[8, 9]));
}

#[test]
fn a_dyn_field_takes_only_a_dyn_value_of_its_trait() {
    let src = "trait Sh {
    fn area(let self: Self) -> i64
}
record C { r: i64 }
impl Sh for C {
    fn area(let self: C) -> i64 {
        let r: i64 = self.r
        ret r
    }
}
record H { s: dyn Sh }
fn main() -> i64 {
    let v: Str = \"x\"
    let a: H = H { s: v }
    let c: C = C { r: 1 }
    let b: H = H { s: c }
    let e: C = C { r: 2 }
    let d: dyn Sh = dyn move e
    let f: H = H { s: d }
    ret 0
}
";
    assert_eq!(codes(src), e201(&[15, 17]));
}

#[test]
fn an_element_read_has_its_list_element_type() {
    let src = "fn main() -> i64 {
    var xs: List[Str] = std.list.new[Str]()
    std.list.append[Str](inout xs, sink \"x\")
    let n: i64 = xs[0]
    let s: Str = xs[0]
    var ys: List[i64] = std.list.new[i64]()
    ys[0] = \"y\"
    let h: Fn(let Str) -> i64 = fn[](let s: Str) -> i64 {
        ret 3
    }
    var fs: List[Fn(let Str) -> i64] = std.list.new[Fn(let Str) -> i64]()
    std.list.append[Fn(let Str) -> i64](inout fs, sink h)
    let f: Fn(let i64) -> i64 = fs[0]
    let g: par Fn(let Str) -> i64 = fs[0]
    let k: Fn(let Str) -> i64 = fs[0]
    ret 0
}
";
    assert_eq!(codes(src), e201(&[5, 8, 14, 15]));
}
