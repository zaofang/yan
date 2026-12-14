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
    let checked = yan_check::check_after("t.yag", &src, &m, false, &d);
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
    // The surface check reports it; Yan Core's (since #3253) leaves a body already reported.
    assert_eq!(codes(&src.replace("FROM", "")), ["E414"]);
    assert!(codes(&src.replace("FROM", " from s")).is_empty());
}

/// `main` makes `h` from `CALL`, changes `xs` (or not) and calls `h`.
fn through(decls: &str, call: &str) -> (Vec<String>, Vec<String>) {
    let src = format!(
        "{decls}pub def main() uses io:\n    xs = [1, 2, 3]\n    b = Box(n=1)\n    h = {call}\n    CHANGE\n    io.print(f\"{{h(1)}}\")\n"
    );
    (
        codes(&src.replace("CHANGE", "xs.clear()")),
        codes(&src.replace("CHANGE", "k = 1")),
    )
}

const BOX: &str = "class Box:\n    n: int\n\n";

#[test]
fn a_callable_local_lends_its_closure_argument() {
    let src = "pub def main() uses io:\n    xs = [1, 2, 3]\n    \
               id: Callable[[Callable[[int], int]], Callable[[int], int]] = lambda f: f\n    \
               h = id(adder(xs))\n    CHANGE\n    io.print(f\"{h(1)}\")\n";
    assert_eq!(codes(&src.replace("CHANGE", "xs.clear()")), ["E402"]);
    assert!(codes(&src.replace("CHANGE", "k = 1")).is_empty());
}

#[test]
fn a_method_lends_through_a_projected_receiver_and_an_impl() {
    let free = format!(
        "{BOX}class Outer:\n    inner: Box\n\n\
         def identity(self: Box, f: Callable[[int], int]) -> Callable[[int], int]:\n    return f\n\n"
    );
    let (bad, ok) = through(&free, "Outer(inner=b).inner.identity(adder(xs))");
    assert_eq!(bad, ["E402"]);
    assert!(ok.is_empty(), "{ok:?}");
    let own = format!(
        "{BOX}trait Id:\n    def identity(self: Self, f: Callable[[int], int]) -> Callable[[int], int]: ...\n\n\
         impl Id for Box:\n    def identity(self: Self, f: Callable[[int], int]) -> Callable[[int], int]:\n        return f\n\n"
    );
    let (bad, ok) = through(&own, "b.identity(adder(xs))");
    assert_eq!(bad, ["E402"]);
    assert!(ok.is_empty(), "{ok:?}");
}

#[test]
fn an_impl_method_stores_into_its_var_argument() {
    let src = format!(
        "{BOX}trait Reg:\n    def register(self: Self, var hs: list[Callable[[int], int]], f: Callable[[int], int]) -> None: ...\n\n\
         impl Reg for Box:\n    def register(self: Self, var hs: list[Callable[[int], int]], f: Callable[[int], int]) -> None:\n        hs.append(f)\n\n\
         pub def main() uses io:\n    xs = [1, 2, 3]\n    b = Box(n=1)\n    hs: list[Callable[[int], int]] = []\n    b.register(&hs, adder(xs))\n    CHANGE\n    for g in hs:\n        io.print(f\"{{g(1)}}\")\n"
    );
    assert_eq!(codes(&src.replace("CHANGE", "xs.clear()")), ["E402"]);
    assert!(codes(&src.replace("CHANGE", "k = 1")).is_empty());
}

#[test]
fn a_store_is_recorded_after_the_arguments_run() {
    // `reset(&xs)` changes `xs` before `register` stores what `adder(xs)` borrows.
    let src = "def register(var hs: list[Callable[[int], int]], n: int, f: Callable[[int], int]):\n    hs.append(f)\n    hs.append(lambda i: i + n)\n\n\
               def reset(var xs: list[int]) -> int:\n    xs.append(4)\n    return 0\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3]\n    hs: list[Callable[[int], int]] = []\n    register(&hs, reset(&xs), adder(xs))\n    CHANGE\n    for g in hs:\n        io.print(f\"{g(1)}\")\n";
    assert!(codes(&src.replace("CHANGE", "k = 1")).is_empty());
    assert_eq!(codes(&src.replace("CHANGE", "xs.clear()")), ["E402"]);
}

#[test]
fn a_pending_lambda_lends_its_closure_argument() {
    let src = "pub def main() uses io:\n    xs = [1, 2, 3]\n    id = lambda f: f\n    h = id(adder(xs))\n    CHANGE\n    io.print(f\"{h(1)}\")\n";
    assert_eq!(codes(&src.replace("CHANGE", "xs.clear()")), ["E402"]);
    assert!(codes(&src.replace("CHANGE", "k = 1")).is_empty());
}

#[test]
fn a_nested_store_reaches_the_enclosing_result() {
    // `register` stores what `adder(xs)` borrows into `hs` while `choose`'s arguments run.
    let src = "def register(var hs: list[Callable[[int], int]], f: Callable[[int], int]) -> int:\n    hs.append(f)\n    return 0\n\n\
               def choose(n: int, hs: list[Callable[[int], int]]) -> list[Callable[[int], int]]:\n    return hs.copy()\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3]\n    hs: list[Callable[[int], int]] = []\n    h = choose(register(&hs, adder(xs)), hs)\n    CHANGE\n    io.print(f\"{len(h)}\")\n";
    assert_eq!(codes(&src.replace("CHANGE", "xs.clear()")), ["E402"]);
    assert!(codes(&src.replace("CHANGE", "k = 1")).is_empty());
}

#[test]
fn a_nested_store_reaches_a_list_or_tuple_around_the_result() {
    let decls = "def register(var hs: list[Callable[[int], int]], f: Callable[[int], int]) -> int:\n    hs.append(f)\n    return 0\n\n\
                 def choose(n: int, hs: list[Callable[[int], int]]) -> tuple[list[Callable[[int], int]], int]:\n    return (hs.copy(), n)\n\n";
    for (bind, show) in [
        ("h = [choose(register(&hs, adder(xs)), hs)]", "len(h)"),
        ("h, n = choose(register(&hs, adder(xs)), hs)", "len(h) + n"),
    ] {
        let src = format!(
            "{decls}pub def main() uses io:\n    xs = [1, 2, 3]\n    hs: list[Callable[[int], int]] = []\n    {bind}\n    CHANGE\n    io.print(f\"{{{show}}}\")\n"
        );
        assert_eq!(
            codes(&src.replace("CHANGE", "xs.clear()")),
            ["E402"],
            "{bind}"
        );
        assert!(codes(&src.replace("CHANGE", "k = 1")).is_empty(), "{bind}");
    }
}

#[test]
fn a_pending_lambda_lends_before_it_is_typed() {
    // The escape check runs before the call types `id`; Yan Core refuses the `become` (E273).
    let src = "def wrap(s: View[int]) -> Callable[[int], int]:\n    id = lambda f: f\n    become id(adder(s))\n";
    assert_eq!(codes(src), ["E414", "E273"]);
}

#[test]
fn a_pending_lambda_lends_only_what_its_body_reads() {
    let src = "def wrap(s: View[int]) -> Callable[[int], int]:\n    plain: Callable[[int], int] = lambda i: i\n    discard = lambda x: plain\n    return discard(s)\n";
    assert!(codes(src).is_empty(), "{:?}", codes(src));
}

#[test]
fn a_return_sees_a_store_made_while_it_runs() {
    // `put` stores the closure that borrows `s` into `hs` before `hs[0]` is read (#3368).
    let src = "def put(var hs: list[Callable[[int], int]], f: Callable[[int], int]) -> int:\n    hs.append(f)\n    return 0\n\n\
               def pick[T](_: int, x: T) -> T:\n    return x\n\n\
               def wrap(s: View[int]) -> Callable[[int], int]:\n    hs: list[Callable[[int], int]] = []\n    KW pick(put(&hs, adder(s)), hs[0])\n";
    for kw in ["return", "become"] {
        assert!(
            codes(&src.replace("KW", kw)).contains(&"E414".to_string()),
            "{kw}"
        );
    }
    assert!(
        codes(
            &src.replace("KW", "return")
                .replace("adder(s)", "lambda i: i")
        )
        .is_empty()
    );
}
