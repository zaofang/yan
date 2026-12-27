//! Bounds in hand-written Yan Core (#2140 item 11): E200, E343, E297, E296 and E221, as the
//! elaborator reports them for Yan and Yan Agent.

use crate::check;

/// The bound codes of `src` with their lines and columns.
fn codes(src: &str) -> Vec<(String, u32, u32)> {
    let src = format!("module t\n{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| ["E200", "E221", "E296", "E297", "E343"].contains(&d.code.as_str()))
        .map(|d| (d.code, d.span.line, d.span.col))
        .collect()
}

fn at(code: &str, line: u32, col: u32) -> (String, u32, u32) {
    (code.to_owned(), line, col)
}

const SHOWN: &str = "trait Shown {\n    fn text(let self: Self) -> Str\n}\n";

#[test]
fn a_bound_or_supertrait_that_names_no_trait_is_e200() {
    let src = "trait Top is Gone {\n    fn top(let self: Self) -> i64\n}\n\
               record Box[T: Type is Lost] { item: T }\n\
               fn id[T: Type is Nope](let x: T) -> T {\n    ret x\n}\n\
               impl Missing for i64 {\n    fn m(let self: i64) -> i64 {\n        ret self\n    }\n}\n";
    assert_eq!(
        codes(src),
        [
            at("E200", 2, 1),
            at("E200", 5, 1),
            at("E200", 6, 4),
            at("E200", 9, 1)
        ]
    );
}

#[test]
fn a_bound_on_a_std_trait_names_a_trait() {
    let src = "fn a[T: Type is Eq + Ord + Hash](let x: T) -> T {\n    ret x\n}\n\
               fn b[T: Type is Drop + Send + Sync + Concurrent](let x: T) -> T {\n    ret x\n}\n";
    assert_eq!(codes(src), []);
}

#[test]
fn a_bound_at_the_wrong_number_of_arguments_is_e343() {
    let src = "trait Into[A: Type] {\n    fn into(let self: Self) -> A\n}\n\
               trait Two is Into {\n    fn two(let self: Self) -> i64\n}\n\
               fn f[T: Type is Into](let x: T) -> T {\n    ret x\n}\n\
               fn g[T: Type is Into[Str]](let x: T) -> T {\n    ret x\n}\n";
    assert_eq!(codes(src), [at("E343", 5, 1), at("E343", 8, 4)]);
}

#[test]
fn a_trait_that_reaches_itself_is_e297_at_each_trait_of_the_cycle() {
    let src = "trait A is B {\n    fn a(let self: Self) -> i64\n}\n\
               trait B is A {\n    fn b(let self: Self) -> i64\n}\n\
               trait Loop is Loop {\n    fn l(let self: Self) -> i64\n}\n\
               trait Out is A {\n    fn o(let self: Self) -> i64\n}\n";
    assert_eq!(
        codes(src),
        [at("E297", 2, 1), at("E297", 5, 1), at("E297", 8, 1)]
    );
}

#[test]
fn an_impl_without_an_impl_of_a_supertrait_is_e296() {
    let src = format!(
        "{SHOWN}trait Ranked is Shown + Eq {{\n    fn rank(let self: Self) -> i64\n}}\n\
         record P {{ a: i64 }}\nrecord Q {{ a: i64 }}\n\
         impl Ranked for P {{\n    fn rank(let self: P) -> i64 {{\n        ret 1\n    }}\n}}\n\
         impl Shown for Q {{\n    fn text(let self: Q) -> Str {{\n        ret \"q\"\n    }}\n}}\n\
         impl Ranked for Q {{\n    fn rank(let self: Q) -> i64 {{\n        ret 2\n    }}\n}}\n"
    );
    // `Eq` is a std derive, which leaves no impl in Yan Core (R1373): not E296.
    assert_eq!(codes(&src), [at("E296", 10, 1)]);
}

#[test]
fn a_supertrait_at_arguments_needs_the_impl_at_those_arguments() {
    let src = "trait Into[A: Type] {\n    fn into(let self: Self) -> A\n}\n\
               trait Named is Into[Str] {\n    fn name(let self: Self) -> Str\n}\n\
               record P { a: i64 }\n\
               impl Into[i64] for P {\n    fn into(let self: P) -> i64 {\n        ret 1\n    }\n}\n\
               impl Named for P {\n    fn name(let self: P) -> Str {\n        ret \"p\"\n    }\n}\n";
    assert_eq!(codes(src), [at("E296", 14, 1)]);
}

#[test]
fn a_call_at_a_type_without_an_impl_is_e221() {
    let src = format!(
        "{SHOWN}trait Ranked is Shown {{\n    fn rank(let self: Self) -> i64\n}}\n\
         record P {{ a: i64 }}\n\
         fn show[T: Type is Shown](let x: T) -> Str {{\n    let r: Str = Shown.text(let x)\n    ret r\n}}\n\
         fn via[T: Type is Ranked](let x: T) -> Str {{\n    let r: Str = show[T](let x)\n    ret r\n}}\n\
         fn bad[T: Type](let x: T) -> Str {{\n    let r: Str = show[T](let x)\n    ret r\n}}\n\
         fn main() -> Unit {{\n    let p: P = P {{ a: 1 }}\n    let s: Str = show[P](let p)\n    ret ()\n}}\n"
    );
    assert_eq!(codes(&src), [at("E221", 18, 18), at("E221", 23, 18)]);
}

#[test]
fn a_generic_impl_gives_the_trait_where_its_bounds_hold() {
    let src = format!(
        "{SHOWN}record Box[T: Type] {{ item: T }}\nrecord P {{ a: i64 }}\n\
         impl[T: Type is Shown] Shown for Box[T] {{\n    fn text(let self: Box[T]) -> Str {{\n        ret \"b\"\n    }}\n}}\n\
         impl Shown for i64 {{\n    fn text(let self: i64) -> Str {{\n        ret \"i\"\n    }}\n}}\n\
         fn show[T: Type is Shown](let x: T) -> Str {{\n    let r: Str = Shown.text(let x)\n    ret r\n}}\n\
         fn ok(let b: Box[i64]) -> Str {{\n    let r: Str = show[Box[i64]](let b)\n    ret r\n}}\n\
         fn no(let b: Box[P]) -> Str {{\n    let r: Str = show[Box[P]](let b)\n    ret r\n}}\n"
    );
    assert_eq!(codes(&src), [at("E221", 26, 18)]);
}

#[test]
fn a_written_instance_meets_its_type_parameter_bounds() {
    let src = format!(
        "{SHOWN}record Box[T: Type is Shown] {{ item: T }}\nrecord P {{ a: i64 }}\n\
         fn hold(let b: Box[P]) -> Unit {{\n    ret ()\n}}\n\
         fn wrap[T: Type is Shown](let x: T) -> Box[T] {{\n    let b: Box[T] = Box[T] {{ item: x }}\n    ret b\n}}\n\
         fn bare[T: Type](let x: T) -> Unit {{\n    let b: Box[T] = Box[T] {{ item: x }}\n    ret ()\n}}\n"
    );
    assert_eq!(codes(&src), [at("E221", 7, 4), at("E221", 15, 5)]);
}

#[test]
fn a_trait_default_body_holds_its_trait_on_self() {
    let src = format!(
        "{SHOWN}fn show[T: Type is Shown](let x: T) -> Str {{\n    let r: Str = Shown.text(let x)\n    ret r\n}}\n\
         trait Titled is Shown {{\n    fn title(let self: Self) -> Str {{\n        let r: Str = show[Self](let self)\n        ret r\n    }}\n}}\n"
    );
    assert_eq!(codes(&src), []);
}

#[test]
fn a_dyn_type_that_names_no_trait_is_e200() {
    let src =
        format!("{SHOWN}fn f(let x: dyn Nope, let y: dyn Shown) -> Unit {{\n    ret ()\n}}\n");
    assert_eq!(codes(&src), [at("E200", 5, 4)]);
}
