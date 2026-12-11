//! A closure or type parameter passes on the sources its argument carries, to the call's result
//! and to each `var` argument that can hold them (RFC 0180, #3299), and a `become` is checked as
//! the value it returns (#3343).

use super::*;

const ADDER: &str =
    "def adder(s: View[int]) -> Callable[[int], int] from s:\n    return lambda i: s[i] + 1\n\n";

/// The Yan Agent program `ADDER` + `src`, lowered and checked: the error codes of both passes.
fn codes(src: &str) -> Vec<String> {
    let src = format!("{ADDER}{src}");
    let (m, d) = yan_yag::parse("t.yag", &src, false);
    assert!(d.is_empty(), "{d:?}");
    let (m, d) =
        elaborate("t.yag", &src, &m.expect("parses"), Options::default()).expect("supported");
    let checked = yan_check::check("t.yag", &src, &m);
    d.iter()
        .chain(&checked)
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code.clone())
        .collect()
}

#[test]
fn a_closure_parameter_lends_its_argument_to_the_result() {
    let src = "def identity(f: Callable[[int], int]) -> Callable[[int], int]:\n    return f\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3]\n    h = identity(adder(xs))\n    CHANGE\n    io.print(f\"{h(1)}\")\n";
    assert_eq!(codes(&src.replace("CHANGE", "xs.clear()")), ["E402"]);
    assert!(codes(&src.replace("CHANGE", "k = 1")).is_empty());
}

#[test]
fn a_type_parameter_lends_its_argument_to_the_result_and_var_arguments() {
    let ident = "def ident[T](x: T) -> T:\n    return x\n\n\
                 pub def main() uses io:\n    xs = [1, 2, 3]\n    v: View[int] = xs\n    w = ident(v)\n    xs.clear()\n    io.print(f\"{len(w)}\")\n";
    assert_eq!(codes(ident), ["E402"]);
    let put = "def put[T](var ys: list[T], x: T):\n    ys.append(x)\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3]\n    v: View[int] = xs\n    vs: list[View[int]] = []\n    put(&vs, v)\n    xs.clear()\n    for w in vs:\n        io.print(f\"{len(w)}\")\n";
    assert_eq!(codes(put), ["E402"]);
}

#[test]
fn a_key_function_that_is_only_called_lends_nothing() {
    let src = "def sort_by(xs: list[int], key: Callable[[int], int]) -> list[int]:\n    return sorted(xs, key=key)\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3]\n    v: View[int] = xs\n    ys = sort_by(xs, lambda i: 0 - v[i - 1])\n    xs.append(len(ys))\n    io.print(f\"{len(xs)}\")\n";
    assert!(codes(src).is_empty(), "{:?}", codes(src));
}

#[test]
fn a_become_is_checked_as_the_value_it_returns() {
    let src = "def wrap(s: View[int]) -> Callable[[int], int]FROM:\n    become adder(s)\n";
    // Both passes report it: the surface check here, Yan Core's since #3253.
    assert_eq!(codes(&src.replace("FROM", "")), ["E414", "E414"]);
    assert!(codes(&src.replace("FROM", " from s")).is_empty());
}
