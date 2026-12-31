//! A module item a name stands for where no binding shadows it is no binding (3.5): a sum's
//! variant, a module function, a `lazy` item and an extern static are neither `var` bindings nor
//! `inout` parameters, so an assignment rooted at one, whole or in part, and an `inout` argument
//! naming one are E403 (4.1), as for a constant. A name that is neither a binding nor a module
//! item is E200; `_` discards (R1341). A read of a variant without fields of a sum without type
//! parameters, or of a function that is not generic, has the value's type (#4619).

use crate::check;

fn codes(body: &str) -> Vec<(String, u32, u32)> {
    let src = format!(
        "module t\n\
         sum Color {{ Red, Blue }}\n\
         sum Shape {{ Dot, Sq {{ side: i64 }} }}\n\
         unsafe extern \"C\" lib c link \"c\" {{\n    safe static counter: i64\n}}\n\
         fn table() -> List[i64] {{\n    let xs: List[i64] = std.list.new[i64]()\n    ret xs\n}}\n\
         lazy T: List[i64] = t.table\n\
         fn one() -> i64 {{\n    ret 1\n}}\n\
         fn bump(inout n: i64) -> Unit {{\n    n = add_checked_i64(let n, let 1)\n    ret ()\n}}\n\
         fn paint(inout c: Color) -> Unit {{\n    c = Blue\n    ret ()\n}}\n\
         fn tell(let s: Str) -> Unit {{\n    ret ()\n}}\n\
         fn f() -> Unit {{\n{body}    ret ()\n}}\n"
    );
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .map(|d| (d.code, d.span.line, d.span.col))
        .collect()
}

fn e(code: &str, line: u32, col: u32) -> (String, u32, u32) {
    (code.into(), line, col)
}

/// The body's first line.
const L: u32 = 27;

#[test]
fn assigning_a_module_item_is_e403() {
    assert_eq!(codes("    Red = Blue\n"), [e("E403", L, 5)]);
    assert_eq!(codes("    None = None\n"), [e("E403", L, 5)]);
    assert_eq!(codes("    counter = 5\n"), [e("E403", L, 5)]);
    assert_eq!(codes("    one = one\n"), [e("E403", L, 5)]);
    assert_eq!(
        codes("    T = std.list.new[i64]()\n    T[0] = 3\n"),
        [e("E403", L, 5), e("E403", L + 1, 5)]
    );
}

#[test]
fn a_module_item_passed_inout_is_e403() {
    assert_eq!(codes("    paint(inout Red)\n"), [e("E403", L, 17)]);
    assert_eq!(codes("    bump(inout counter)\n"), [e("E403", L, 16)]);
}

#[test]
fn a_name_that_names_nothing_is_e200() {
    assert_eq!(codes("    nothere = 5\n"), [e("E200", L, 5)]);
    assert_eq!(codes("    nothere.f = 3\n"), [e("E200", L, 5)]);
    assert_eq!(codes("    bump(inout nothere)\n"), [e("E200", L, 16)]);
    // `_` discards what is assigned to it (R1341).
    assert_eq!(codes("    _ = one()\n"), []);
}

#[test]
fn a_read_of_a_variant_or_a_function_is_typed() {
    assert_eq!(codes("    let s: Str = Red\n"), [e("E201", L, 18)]);
    assert_eq!(codes("    let s: Str = Dot\n"), [e("E201", L, 18)]);
    assert_eq!(codes("    let s: Str = one\n"), [e("E201", L, 18)]);
    assert_eq!(codes("    tell(let Red)\n"), [e("E201", L, 14)]);
    let body = "    let c: Color = Red\n    let d: Shape = Dot\n    \
                let g: Fn() -> i64 = one\n    var x: Color = Red\n    x = Blue\n";
    assert_eq!(codes(body), []);
}

#[test]
fn an_extern_static_is_read_by_a_call_through_its_library() {
    let src = "module t\n\
               unsafe extern \"C\" lib c link \"c\" {\n    safe static counter: i32\n    \
               unsafe static table: Ptr[i64]\n}\n\
               fn f(cap c: C) -> i32 {\n    let x: i32 = counter(cap c)\n    \
               let p: Ptr[i64] = table(cap c)\n    let y: i64 = counter(cap c)\n    \
               let z: i32 = counter\n    ret x\n}\n\
               fn g() -> i32 {\n    let x: i32 = counter()\n    ret x\n}\n";
    let m = yan_core::parse("t.yir", src).0.unwrap();
    let got: Vec<_> = (check("t.yir", src, &m).into_iter())
        .map(|d| (d.code, d.span.line, d.span.col))
        .collect();
    let want = [
        e("E903", 8, 23),
        e("E201", 9, 18),
        e("E017", 10, 18),
        e("E301", 14, 18),
    ];
    assert_eq!(got, want);
}

#[test]
fn a_local_shadows_a_function_of_its_name() {
    let body = "    var one: Str = \"a\"\n    one = \"b\"\n    tell(let one)\n";
    assert_eq!(codes(body), []);
}

#[test]
fn a_module_item_or_nothing_passed_inout_in_a_contract() {
    let src = "module t\n\
               sum Color { Red, Blue }\n\
               fn paint(inout c: Color) -> bool {\n    ret true\n}\n\
               fn f() -> Unit\n    requires paint(inout Red)\n    requires paint(inout nothere)\n\
               {\n    ret ()\n}\n";
    let m = yan_core::parse("t.yir", src).0.unwrap();
    let got: Vec<_> = (check("t.yir", src, &m).into_iter())
        .map(|d| (d.code, d.span.line, d.span.col))
        .collect();
    assert_eq!(got, [e("E621", 7, 20), e("E200", 8, 26)]);
}
