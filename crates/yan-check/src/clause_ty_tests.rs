//! A contract clause and an `assert` are checked as an expression of the body (R1609, #4300), and a
//! read of a name that names nothing is E200 (R1610, #4622).

use crate::check;

/// The codes of `src`, in order, each with its line.
fn codes(src: &str) -> Vec<(String, u32)> {
    let src = format!("module t\n{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(d.is_empty(), "{d:?}");
    (check("t.yir", &src, &m.unwrap()).into_iter())
        .map(|d| (d.code, d.span.line - 1))
        .collect()
}

/// The code a function with the clause `c` gets, over `n: i64`, `g: Fn() -> bool` and `u: u8`.
fn clause(c: &str) -> Option<String> {
    let src = format!(
        "record Bad {{}}
fn may(let a: i64) -> bool fail Bad {{
    ret true
}}
fn f(let n: i64, let g: Fn() -> bool, let u: u8) -> i64 {c} {{
    ret n
}}
"
    );
    let mut got = codes(&src);
    assert!(got.len() < 2, "{c}: {got:?}");
    got.pop().map(|(code, _)| code)
}

#[test]
fn a_clause_has_its_scope_and_type() {
    let wrong = [
        ("requires nope(let n)", "E200"),
        ("requires eq_i64(let n, let zz)", "E200"),
        ("requires eq_i64(let old_n, let n)", "E200"),
        ("requires eq_i64(let out, let n)", "E200"),
        ("ensures eq_i64(let old_q, let n)", "E200"),
        ("cost steps <= n, alloc <= zz", "E200"),
        ("requires lt_i64(let n)", "E202"),
        ("requires eq_i64(let n, let \"x\")", "E201"),
        ("requires add_checked_i64(let n, let 1)", "E201"),
        ("requires n", "E201"),
        ("ensures out", "E201"),
        ("cost steps <= g()", "E201"),
        ("example eq_i64(let zz, let 1)", "E200"),
        ("requires may(let n)", "E315"),
    ];
    for (c, code) in wrong {
        assert_eq!(clause(c).as_deref(), Some(code), "{c}");
    }
    let right = [
        "requires g()",
        "requires true",
        "ensures eq_i64(let out, let old_n)",
        "ensures old_g()",
        "decreases n, u",
        "decreases g",
        "cost steps <= u",
    ];
    for c in right {
        assert_eq!(clause(c), None, "{c}");
    }
}

#[test]
fn an_assert_and_a_loop_clause_too() {
    let src = "fn f(let n: i64) -> i64 {
    assert n
    var k: i64 = 0
    loop 'l invariant k decreases k {
        break 'l
    }
    ret n
}
";
    let e = |l| ("E201".to_owned(), l);
    assert_eq!(codes(src), [e(2), e(4)]);
}

#[test]
fn a_read_of_a_name_that_names_nothing() {
    let src = "record P { x: i64 }
fn P.m(let p: P) -> i64 {
    ret 1
}
const TOP: i64 = 3
fn f(let p: P) -> i64 {
    let a: i64 = nothere
    let b: i64 = nothing.x
    let c: i64 = TOP
    ret lost
}
";
    let e = |l| ("E200".to_owned(), l);
    assert_eq!(codes(src), [e(7), e(8), e(10)]);
}
