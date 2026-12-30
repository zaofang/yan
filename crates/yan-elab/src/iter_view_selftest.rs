//! A lazy iterator holds what it is built from (R1335): an adapter keeps its input iterator and
//! its closure, and an iterator over a view keeps the view, so the iterator carries their
//! sources (4.5, #3335). Both the elaborator and the Core checker see this.

use super::*;

/// The Yan Agent program `src`, lowered and checked: the distinct error codes of both passes.
fn codes(src: &str) -> Vec<String> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (m, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
    let checked = yan_check::check("t.yag", src, &m);
    d.iter()
        .chain(&checked)
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code.clone())
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect()
}

const MAIN: &str = "pub def main() uses io:\n    xs = [1, 2, 3]\n    ys = [1, 2, 3]\n    v: View[int] = xs\n    it = ITER\n    xs.clear()\n    for k in it:\n        io.print(f\"{k}\")\n";

#[test]
fn an_iterator_keeps_the_views_it_was_built_from() {
    for it in [
        // The adapter's closure captures the view.
        "ys.iter().filter(lambda i: v[0] < i)",
        // The iterator runs over the view.
        "v.iter().map(lambda i: i + 1)",
        // The closure reaches `xs`, which `clear` makes a `var`, by reference (R1587).
        "ys.iter().filter(lambda i: xs[0] < i)",
    ] {
        assert_eq!(codes(&MAIN.replace("ITER", it)), ["E402"], "{it}");
    }
    // `list.iter` copies its list.
    let it = "xs.iter().map(lambda i: i + 1)";
    assert!(codes(&MAIN.replace("ITER", it)).is_empty());
}

#[test]
fn a_function_returning_an_iterator_lends_its_from_sources() {
    let src = "def it(s: View[int]) -> iter[int] from s:\n    return s.iter()\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3]\n    v: View[int] = xs\n    j = it(v)\n    xs.clear()\n    for k in j:\n        io.print(f\"{k}\")\n";
    assert_eq!(codes(src), ["E402"]);
}

#[test]
fn a_returned_iterator_names_what_it_borrows() {
    let src = "def mk(xs: View[int]) -> iter[int]FROM:\n    return BODY\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3]\n    io.print(f\"{mk(xs).count()}\")\n";
    for body in ["xs.iter().filter(lambda i: xs[0] < i)", "xs.iter()"] {
        let src = src.replace("BODY", body);
        assert_eq!(codes(&src.replace("FROM", "")), ["E414"], "{body}");
        assert!(codes(&src.replace("FROM", " from xs")).is_empty(), "{body}");
    }
}

#[test]
fn an_iterator_parameter_is_passed_on_as_itself() {
    // Like a closure parameter (#3299), an iterator parameter owns no storage the result views.
    let src = "def mymap(it: iter[int], f: Callable[[int], int]) -> iter[int]:\n    return it.map(f)\n\n\
               pub def main() uses io:\n    io.print(f\"{mymap([1, 2].iter(), lambda v: v + 1).sum()}\")\n";
    assert!(codes(src).is_empty());
}

#[test]
fn rebinding_what_an_iterator_was_built_from_frees_nothing_it_holds() {
    // The iterator holds the view's sources, not the view or iterator binding it came from, so
    // rebinding that binding is fine; changing the list it views is not.
    let src = "pub def main() uses io:\n    xs = [1, 2, 3]\n    ys = [4, 5, 6]\n    v: View[int] = xs\n    it = v.iter()\n    out = ITER\n    CHANGE\n    for k in out:\n        io.print(f\"{k}\")\n    io.print(f\"{len(v)} {it.count()}\")\n";
    for it in ["it.map(lambda i: i + 1)", "it.take(1)"] {
        let src = src.replace("ITER", it);
        for change in ["it = v.iter()", "v = ys\n    it = v.iter()"] {
            assert!(
                codes(&src.replace("CHANGE", change)).is_empty(),
                "{it} {change}"
            );
        }
        assert_eq!(
            codes(&src.replace("CHANGE", "xs.clear()\n    it = v.iter()")),
            ["E402"],
            "{it}"
        );
    }
}

#[test]
fn an_iterator_passed_through_a_wrapper_keeps_its_sources() {
    // A wrapper with no `from` hands back the argument iterator, so the result borrows what the
    // argument borrows (#3555).
    let src = "def mymap(it: iter[int], f: Callable[[int], int]) -> iter[int]:\n    return BODY\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3]\n    v: View[int] = xs\n    j = mymap(v.iter(), lambda i: i + 1)\n    CHANGE\n    for k in j:\n        io.print(f\"{k}\")\n";
    for body in ["it.map(f)", "it"] {
        let src = src.replace("BODY", body);
        assert_eq!(
            codes(&src.replace("CHANGE", "xs.clear()")),
            ["E402"],
            "{body}"
        );
        assert!(codes(&src.replace("CHANGE", "pass")).is_empty(), "{body}");
    }
}

#[test]
fn a_conditional_passes_iterator_parameters_on_as_themselves() {
    let src = "def choose(a: iter[int], b: iter[int], c: bool) -> iter[int]:\n    return a if c else b\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3]\n    v: View[int] = xs\n    j = choose(v.iter(), [4].iter(), True)\n    CHANGE\n    for k in j:\n        io.print(f\"{k}\")\n";
    assert!(codes(&src.replace("CHANGE", "pass")).is_empty());
    assert_eq!(codes(&src.replace("CHANGE", "xs.clear()")), ["E402"]);
}
