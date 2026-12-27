//! A closure given to a call of a function value may capture only the capabilities the value's
//! type names in `uses`, as one given to a declared callee may capture only what the callee
//! declares: E301 at the argument (R1025, #4403), and for a value that may hold such a closure
//! too (R1526). One at a parameter of the value's type that says `uses none` may capture none
//! (RFC 0229 D2).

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

fn at(code: &str, lines: &[u32]) -> Vec<(String, u32)> {
    lines.iter().map(|l| (code.to_owned(), *l)).collect()
}

/// `run`, holding `io`, calls `take`, of type `Fn(let Fn(let Str) -> Unit {inner}) -> Unit
/// {outer}`, with a closure that captures `io`, on line 7 or 8, through `pass` (the closure itself,
/// or a binding that holds it).
fn run(outer: &str, inner: &str, pass: &str) -> String {
    format!(
        "fn run(cap io: Io, let take: Fn(let Fn(let Str) -> Unit{inner}) -> Unit{outer}) -> Unit {{
    let k: Fn(let Str) -> Unit = fn [let io](let s: Str) -> Unit {{
        let u: Unit = std.io.print(cap io, let s)
        ret u
    }}
{pass}
}}
"
    )
}

const DIRECT: &str = "    let n: Unit = take(let k)\n    ret n";
const HELD: &str = "    let j: Fn(let Str) -> Unit = k\n    let n: Unit = take(let j)\n    ret n";

#[test]
fn a_function_value_callee_declares_what_its_type_names() {
    // No `uses`, or `uses none`, names none: the call cannot pass `io` (R1025).
    assert_eq!(codes(&run("", "", DIRECT)), at("E301", &[7]));
    assert_eq!(codes(&run(" uses none", "", DIRECT)), at("E301", &[7]));
    // A type that names `io` passes it from `run`'s scope.
    assert_eq!(codes(&run(" uses io", "", DIRECT)), []);
    // A value that holds the closure is checked as the closure is (R1526).
    assert_eq!(codes(&run("", "", HELD)), at("E301", &[8]));
    assert_eq!(codes(&run(" uses io", "", HELD)), []);
}

#[test]
fn a_parameter_of_the_type_with_uses_none_forbids_every_capability() {
    // Whatever the value's type names (RFC 0229 D2).
    assert_eq!(
        codes(&run(" uses io", " uses none", DIRECT)),
        at("E301", &[7])
    );
    assert_eq!(codes(&run(" uses io", " uses io", DIRECT)), []);
}

#[test]
fn a_closure_that_captures_nothing_fits_any_function_value() {
    let src = "fn run(let take: Fn(let Fn(let Str) -> Unit uses none) -> Unit uses none) -> Unit {
    let k: Fn(let Str) -> Unit = fn [](let s: Str) -> Unit {
        ret ()
    }
    let n: Unit = take(let k)
    ret n
}
";
    assert_eq!(codes(src), []);
}
