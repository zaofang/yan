//! A closure that owns a `@linear` value goes only where its owner keeps it to one call
//! (RFC 0217, `keeps`).

use crate::check;

fn codes(src: &str) -> Vec<(String, u32)> {
    let src = format!("module t\n{HANDLE}{src}");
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

/// Lines 2 to 6.
const HANDLE: &str = "@linear
record Handle { fd: i64 }
fn close(sink h: Handle) -> i64 {
    ret 0
}
";

/// `main` gives `g`, a closure that owns a `Handle` when `linear`, to `call` on line 13.
fn caller(callee: &str, call: &str, linear: bool) -> String {
    let capture = if linear { "sink h" } else { "" };
    let body = if linear {
        "let n: i64 = close(sink h)\n        ret n"
    } else {
        "let n: i64 = 7\n        ret n"
    };
    format!(
        "fn main() -> Unit {{
    let h: Handle = Handle {{ fd: 3 }}
    let g: once Fn() -> i64 = once fn [{capture}]() -> i64 {{
        {body}
    }}
    {call}
    ret ()
}}
{callee}"
    )
}

const TWICE: &str = "fn twice(sink f: once Fn() -> i64) -> i64 {
    let k: once Fn() -> i64 = copy f
    let a: i64 = f()
    let b: i64 = k()
    ret a
}
";

#[test]
fn a_callee_that_copies_its_once_parameter_takes_no_linear_closure() {
    let src = caller(TWICE, "let n: i64 = twice(sink g)", true);
    assert_eq!(codes(&src), [("E428".to_owned(), 13)]);
    // A closure that owns nothing `@linear` may still be copied (R1419).
    let src = caller(TWICE, "let n: i64 = twice(sink g)", false);
    assert_eq!(codes(&src), [("E412".to_owned(), 8)], "the unused handle");
}

#[test]
fn a_callee_that_may_leave_its_once_parameter_uncalled_takes_no_linear_closure() {
    let maybe = "fn maybe(sink f: once Fn() -> i64, let c: bool) -> i64 {
    if c {
        let a: i64 = f()
        ret a
    }
    ret 0
}
";
    let src = caller(maybe, "let n: i64 = maybe(sink g, let true)", true);
    assert_eq!(codes(&src), [("E412".to_owned(), 13)]);
    let src = caller(
        "",
        "let l: Lazy[i64] = std.sync.lazy.Lazy[i64](sink g)",
        true,
    );
    assert_eq!(codes(&src), [("E412".to_owned(), 13)]);
}

#[test]
fn a_callee_that_calls_it_once_or_passes_it_on_takes_a_linear_closure() {
    let on = "fn inner(sink f: once Fn() -> i64) -> i64 {
    let a: i64 = f()
    ret a
}
fn outer(sink f: once Fn() -> i64) -> i64 {
    let a: i64 = inner(sink f)
    ret a
}
fn again(sink f: once Fn() -> i64, let n: i64) -> i64 {
    let z: bool = eq_i64(let n, let 0)
    if z {
        let a: i64 = f()
        ret a
    }
    let b: i64 = again(sink f, let 0)
    ret b
}
";
    for call in [
        "let n: i64 = outer(sink g)",
        "let n: i64 = again(sink g, let 2)",
    ] {
        assert_eq!(codes(&caller(on, call, true)), [], "{call}");
    }
}

#[test]
fn a_hidden_linear_value_does_not_leave_its_function() {
    let src = "fn make() -> once Fn() -> i64 {
    let h: Handle = Handle { fd: 3 }
    let g: once Fn() -> i64 = once fn [sink h]() -> i64 {
        let n: i64 = close(sink h)
        ret n
    }
    let k: once Fn() -> i64 = g
    ret k
}
";
    assert_eq!(codes(src), [("E412".to_owned(), 14)]);
}

#[test]
fn a_closure_body_that_takes_a_linear_closure_calls_it() {
    let src = caller(
        "",
        "let c: once Fn() -> i64 = once fn [sink g]() -> i64 {\n        ret 1\n    }\n    let a: i64 = c()",
        true,
    );
    assert_eq!(codes(&src), [("E412".to_owned(), 13)]);
    let src = caller(
        "",
        "let c: once Fn() -> i64 = once fn [sink g]() -> i64 {\n        let a: i64 = g()\n        ret a\n    }\n    let a: i64 = c()",
        true,
    );
    assert_eq!(codes(&src), []);
}

#[test]
fn a_contract_that_copies_its_once_parameter_takes_no_linear_closure() {
    let checked = "fn dupok(let f: once Fn() -> i64) -> bool {
    let c: once Fn() -> i64 = copy f
    let r: i64 = c()
    ret true
}
fn checked(sink f: once Fn() -> i64) -> i64 requires dupok(let f) {
    let a: i64 = f()
    ret a
}
";
    let src = caller(checked, "let n: i64 = checked(sink g)", true);
    assert_eq!(codes(&src), [("E428".to_owned(), 13)]);
}
