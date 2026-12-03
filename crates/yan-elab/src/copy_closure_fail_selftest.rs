//! A copy of a failing closure, an `if` or `match` result and a `var` written from one fail
//! as the original does: a direct call of any of them is a fallible call (R1199, #2686).

use super::*;

const CHECK: &str = "class Bad:\n    code: int\n\n\
    def check(x: int) -> int fail Bad:\n    if x < 0:\n        fail Bad(code=x)\n    return x\n\n";

/// The Yan Agent program `CHECK` + `src`, lowered and checked: the error codes of both passes.
fn codes(src: &str) -> Vec<String> {
    let src = format!("{CHECK}{src}");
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

/// The output of `src` on the interpreter; it must lower and check clean.
fn run(src: &str) -> String {
    let c = codes(src);
    assert!(c.is_empty(), "{c:?}");
    let src = format!("{CHECK}{src}");
    let (m, _) = yan_yag::parse("t.yag", &src, false);
    let (m, _) =
        elaborate("t.yag", &src, &m.expect("parses"), Options::default()).expect("supported");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    String::from_utf8(out).expect("utf-8")
}

#[test]
fn a_bare_call_of_a_copy_is_e315() {
    let src = "def bare(x: int) -> int fail Bad:\n    \
               g: Callable[[int], int] = lambda w: check(w)?\n    \
               h = g\n    r = h(x)\n    return r\n";
    assert_eq!(codes(src), ["E315"]);
}

#[test]
fn an_if_result_is_fallible_with_question_mark() {
    let src = "def pick(c: bool, x: int) -> int fail Bad:\n    \
               k: Callable[[int], int] = lambda w: w\n    \
               g: Callable[[int], int] = lambda w: check(w)?\n    \
               h = g if c else k\n    return h(x)?\n";
    assert_eq!(codes(src), Vec::<String>::new());
}

#[test]
fn copies_if_and_match_results_and_vars_are_handled_at_their_call() {
    let src = "def copied(x: int) -> int fail Bad:\n    \
               g: Callable[[int], int] = lambda w: check(w)?\n    h = g\n    return h(x)?\n\n\
               def picked(c: bool, x: int) -> int:\n    \
               k: Callable[[int], int] = lambda w: w + 100\n    \
               g: Callable[[int], int] = lambda w: check(w)?\n    \
               h = g if c else k\n    return h(x) else e -> e.code - 1000\n\n\
               def matched(n: int, x: int) -> str:\n    \
               k: Callable[[int], int] = lambda w: w + 100\n    \
               g: Callable[[int], int] = lambda w: check(w)?\n    \
               h: Callable[[int], int] = lambda w: w\n    \
               match n:\n        case 0:\n            h = g\n        case _:\n            h = k\n    \
               r: Result[int, Bad] = h(x)\n    \
               match r:\n        case Ok(value=v):\n            return f\"ok {v}\"\n        \
               case Err(error=e):\n            return f\"bad {e.code}\"\n\n\
               def assigned(c: bool, x: int) -> int fail Bad:\n    \
               g: Callable[[int], int] = lambda w: check(w)?\n    \
               h: Callable[[int], int] = lambda w: w + 100\n    \
               if c:\n        h = g\n    return h(x)?\n\n\
               pub def main() uses io:\n    \
               io.print(f\"{copied(3) else e -> 0} {copied(-3) else e -> e.code}\")\n    \
               io.print(f\"{picked(True, 4)} {picked(True, -4)} {picked(False, -4)}\")\n    \
               io.print(f\"{matched(0, 5)} {matched(0, -5)} {matched(1, -5)}\")\n    \
               io.print(f\"{assigned(True, -6) else e -> e.code} {assigned(False, -6) else e -> 0}\")\n";
    assert_eq!(run(src), "3 -3\n4 -1004 96\nok 5 bad -5 ok 95\n-6 94\n");
}

#[test]
fn an_unhandled_copy_in_a_function_without_fail_is_e315() {
    // The copy's call is bare, so the closure's failure has nowhere to go.
    let src = "def bare(c: bool, x: int) -> int:\n    \
               k: Callable[[int], int] = lambda w: w\n    \
               g: Callable[[int], int] = lambda w: check(w)?\n    \
               h = g if c else k\n    return h(x)\n";
    let c = codes(src);
    assert!(c.contains(&"E315".to_owned()), "{c:?}");
}
