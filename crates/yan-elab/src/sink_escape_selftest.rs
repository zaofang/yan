//! A closure passed to a `sink` parameter escapes, so it may not capture a view or borrow one
//! (4.6, E406, #3333).

use super::*;

/// The Yan Agent program `src`, lowered and checked: the distinct error codes of both passes.
fn codes(src: &str) -> Vec<String> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (m, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
    let checked = yan_check::check_after("t.yag", src, &m, false, &d);
    d.iter()
        .chain(&checked)
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code.clone())
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect()
}

const SRC: &str = "def adder(s: View[int]) -> Callable[[int], int] from s:\n    return lambda i: s[i] + 1\n\n\
                   def keep(take f: Callable[[int], int]) -> Callable[[int], int]:\n    return f\n\n\
                   pub def main() uses io:\n    xs = [1, 2, 3]\n    v: View[int] = xs\n    f = lambda i: v[i] + 1\n    g = keep(ARG)\n    io.print(f\"{g(1)}\")\n";

#[test]
fn a_closure_that_holds_a_view_does_not_escape_through_a_sink_parameter() {
    for arg in ["lambda i: v[i] + 1", "adder(xs)", "f"] {
        assert_eq!(codes(&SRC.replace("ARG", arg)), ["E406"], "{arg}");
    }
}

#[test]
fn a_closure_that_holds_no_view_passes_to_a_sink_parameter() {
    assert!(codes(&SRC.replace("ARG", "lambda i: i + 1")).is_empty());
}

#[test]
fn a_record_that_holds_a_borrowing_closure_does_not_escape_through_a_sink_parameter() {
    let src = "class Holder:\n    f: Callable[[int], int]\n\n\
               def adder(s: View[int]) -> Callable[[int], int] from s:\n    return lambda i: s[i] + 1\n\n\
               def keep(take b: Holder) -> Holder:\n    return b\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3]\n    b = Holder(f=lambda i: i)\n    b.f = adder(xs)\n    g = keep(b)\n    h = g.f\n    io.print(f\"{h(1)}\")\n";
    assert_eq!(codes(src), ["E406"]);
}

#[test]
fn a_closure_parameter_passes_to_a_sink_parameter_through_a_conditional() {
    let src = "def keep(take f: Callable[[int], int]) -> Callable[[int], int]:\n    return f\n\n\
               def pick(f: Callable[[int], int], flag: bool) -> int:\n    g = keep(f if flag else f)\n    return g(1)\n\n\
               pub def main() uses io:\n    io.print(f\"{pick(lambda i: i, True)}\")\n";
    assert!(codes(src).is_empty(), "{:?}", codes(src));
}
