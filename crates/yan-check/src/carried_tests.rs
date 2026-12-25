//! A closure passed to a parameter that passes it on keeps its captured capabilities in the
//! call's result and in the call's `var` arguments (RFC 0215, `carried`).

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

const PASS: &str = "fn identity(cap io: Io, let f: Fn(let Str) -> Unit) -> Fn(let Str) -> Unit {
    let g: Fn(let Str) -> Unit = copy f
    ret g
}
fn ident[T: Type](cap io: Io, let x: T) -> T {
    let y: T = copy x
    ret y
}
fn count(cap io: Io, let f: Fn(let Str) -> Unit) -> i64 {
    f(let \"x\")
    ret 1
}
fn keep(cap io: Io, inout xs: List[Fn(let Str) -> Unit], let f: Fn(let Str) -> Unit) -> Unit {
    let g: Fn(let Str) -> Unit = copy f
    let u: Unit = std.list.append[Fn(let Str) -> Unit](inout xs, sink g)
    ret u
}
fn quiet(let f: Fn(let Str) -> Unit) -> Unit {
    f(let \"x\")
    ret ()
}
";

/// A function of `PASS`'s module that makes the closure `k`, capturing `io`, then runs `body`;
/// `k` is on line 24.
fn with_closure(ret: &str, body: &str) -> String {
    format!(
        "{PASS}fn later(cap io: Io) -> {ret} {{
    let k: Fn(let Str) -> Unit = fn [let io](let s: Str) -> Unit {{
        let u: Unit = std.io.print(cap io, let s)
        ret u
    }}
{body}
}}
"
    )
}

#[test]
fn a_result_that_may_hold_the_closure_escapes_with_its_capability() {
    let f = "Fn(let Str) -> Unit";
    for call in [
        "identity(cap io, let k)",
        "ident[Fn(let Str) -> Unit](cap io, let k)",
    ] {
        let src = with_closure(f, &format!("    let r: {f} = {call}\n    ret r"));
        assert_eq!(codes(&src), [("E306".to_owned(), 24)], "{call}");
        // Two calls deep, through a local: still the closure.
        let src = with_closure(
            f,
            &format!(
                "    let r: {f} = {call}\n    let r2: {f} = identity(cap io, let r)\n    ret r2"
            ),
        );
        assert_eq!(codes(&src), [("E306".to_owned(), 24)], "{call}");
    }
}

#[test]
fn a_var_argument_that_may_hold_the_closure_escapes_with_it() {
    let f = "Fn(let Str) -> Unit";
    let src = with_closure(
        &format!("List[{f}]"),
        &format!(
            "    var xs: List[{f}] = std.list.new[{f}]()\n    keep(cap io, inout xs, let k)\n    ret xs"
        ),
    );
    assert_eq!(codes(&src), [("E306".to_owned(), 24)]);
}

#[test]
fn a_result_used_where_it_is_made_does_not_escape() {
    let f = "Fn(let Str) -> Unit";
    let src = with_closure(
        "Unit",
        &format!("    let r: {f} = identity(cap io, let k)\n    r(let \"a\")\n    ret ()"),
    );
    assert_eq!(codes(&src), []);
    // A result that cannot hold a closure holds none of its captures.
    let src = with_closure("i64", "    let n: i64 = count(cap io, let k)\n    ret n");
    assert_eq!(codes(&src), []);
}

#[test]
fn a_result_that_may_hold_the_closure_brings_its_capability_to_a_callee() {
    let f = "Fn(let Str) -> Unit";
    let src = with_closure(
        "Unit",
        &format!(
            "    let r: {f} = identity(cap io, let k)\n    let u: Unit = quiet(let r)\n    ret u"
        ),
    );
    assert_eq!(codes(&src), [("E301".to_owned(), 29)]);
}
