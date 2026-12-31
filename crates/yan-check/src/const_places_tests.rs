//! A module constant is a place root of its declared type and read-only data (10.4, R346): a
//! place in one is typed as a `let` local's is (E201, E203), and every write to one, by
//! assignment or as an `inout` argument, whole or in part, is E403 (4.1); a local of the same
//! name shadows it (#4616).

use crate::check;

fn codes(body: &str) -> Vec<(String, u32, u32)> {
    let src = format!(
        "module t\n\
         record P {{ x: i64, y: i64 }}\n\
         record Q {{ p: P, xs: List[i64] }}\n\
         const N: i64 = 4\n\
         const R: P = P {{ x: 4, y: 5 }}\n\
         const C: Q = Q {{ p: P {{ x: 1, y: 2 }}, xs: [3, 4] }}\n\
         const XS: List[i64] = [10, 20]\n\
         fn bump(inout n: i64) -> Unit {{\n    n = add_checked_i64(let n, let 1)\n    ret ()\n}}\n\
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

/// The body's first line is line 13.
const L: u32 = 13;

#[test]
fn reads_of_a_constant_and_its_parts_are_clean() {
    let body = "    let a: i64 = N\n    let b: i64 = R.y\n    let c: i64 = C.p.x\n    \
                let d: i64 = C.xs[1]\n    let g: i64 = XS[0]\n    \
                let s: Str = std.fmt.show[i64](let N)\n";
    assert_eq!(codes(body), []);
}

#[test]
fn writing_a_whole_constant_is_e403() {
    assert_eq!(codes("    N = 5\n"), [e("E403", L, 5)]);
    assert_eq!(codes("    bump(inout N)\n"), [e("E403", L, 16)]);
}

#[test]
fn writing_a_field_or_element_of_a_constant_is_e403() {
    assert_eq!(codes("    R.y = 7\n"), [e("E403", L, 5)]);
    assert_eq!(codes("    C.p.x = 7\n"), [e("E403", L, 5)]);
    assert_eq!(codes("    XS[0] = 7\n"), [e("E403", L, 5)]);
    assert_eq!(codes("    C.xs[1] = 7\n"), [e("E403", L, 5)]);
}

/// A part passed `inout` is a store into the constant once the call returns (RFC 0191): E403,
/// as for a part of a `let` local, not E017.
#[test]
fn a_part_of_a_constant_passed_inout_is_e403() {
    assert_eq!(codes("    bump(inout R.y)\n"), [e("E403", L, 5)]);
    assert_eq!(codes("    bump(inout C.p.y)\n"), [e("E403", L, 5)]);
    assert_eq!(codes("    bump(inout XS[1])\n"), [e("E403", L, 5)]);
}

#[test]
fn a_part_of_a_constant_is_typed() {
    assert_eq!(codes("    let s: Str = N\n"), [e("E201", L, 18)]);
    assert_eq!(codes("    let s: Str = R.y\n"), [e("E201", L, 18)]);
    assert_eq!(codes("    let s: Str = XS[0]\n"), [e("E201", L, 18)]);
    assert_eq!(codes("    let s: Str = C.p.x\n"), [e("E201", L, 18)]);
    assert_eq!(codes("    let s: Str = C.xs[0]\n"), [e("E201", L, 18)]);
    assert_eq!(codes("    let t: i64 = R.z\n"), [e("E203", L, 20)]);
    assert_eq!(codes("    let t: i64 = C.p.z\n"), [e("E203", L, 22)]);
    assert_eq!(
        codes("    R.y = \"a\"\n"),
        [e("E403", L, 5), e("E201", L, 11)]
    );
    // An index into a constant is an integer, as into a local (#4406).
    assert_eq!(
        codes("    let k: Str = \"a\"\n    let t: i64 = XS[k]\n"),
        [e("E201", L + 1, 21)]
    );
}

#[test]
fn a_local_shadows_a_constant_of_its_name() {
    let body = "    var N: i64 = 1\n    N = 2\n    bump(inout N)\n    \
                var R: P = P { x: 1, y: 2 }\n    R.y = 3\n    bump(inout R.x)\n    \
                let C: i64 = 3\n    let c: i64 = C\n";
    assert_eq!(codes(body), []);
    // A `let` local of the constant's name is checked as any `let` local.
    let body = "    let R: Str = \"r\"\n    let s: Str = R\n";
    assert_eq!(codes(body), []);
}

#[test]
fn a_constant_passed_inout_in_a_contract_is_e621() {
    let src = "module t\n\
               const N: i64 = 4\n\
               fn pos(inout n: i64) -> bool {\n    ret true\n}\n\
               fn f() -> Unit\n    requires pos(inout N)\n{\n    ret ()\n}\n";
    let m = yan_core::parse("t.yir", src).0.unwrap();
    let got: Vec<_> = (check("t.yir", src, &m).into_iter())
        .map(|d| (d.code, d.span.line, d.span.col))
        .collect();
    assert_eq!(got, [e("E621", 7, 18)]);
}
