//! A lazy std adapter does not run the failing closure it takes: the iterator it returns holds
//! it, and the call that pulls the iterator is the fallible one (R1173, #2663).

use super::*;

const CHECK: &str = "class Bad:\n    code: int\n\n\
    def check(x: int) -> int fail Bad:\n    if x < 0:\n        fail Bad(code=x)\n    return x\n\n";

/// The Yan Agent program `CHECK` + `src`, lowered and checked: the error codes of both passes,
/// and the module printed.
fn yag(src: &str) -> (Vec<String>, String) {
    let src = format!("{CHECK}{src}");
    let (m, d) = yan_yag::parse("t.yag", &src, false);
    assert!(d.is_empty(), "{d:?}");
    let (m, d) =
        elaborate("t.yag", &src, &m.expect("parses"), Options::default()).expect("supported");
    let checked = yan_check::check("t.yag", &src, &m);
    let codes = d
        .iter()
        .chain(&checked)
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code.clone())
        .collect();
    (codes, yan_core::print(&m))
}

/// The output of `src` on the interpreter; it must lower and check clean.
fn run(src: &str) -> String {
    let (codes, _) = yag(src);
    assert!(codes.is_empty(), "{codes:?}");
    let src = format!("{CHECK}{src}");
    let (m, _) = yan_yag::parse("t.yag", &src, false);
    let (m, _) =
        elaborate("t.yag", &src, &m.expect("parses"), Options::default()).expect("supported");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    String::from_utf8(out).expect("utf-8")
}

#[test]
fn a_handler_on_the_adapter_is_refused_because_the_adapter_cannot_fail() {
    // The program of #2663: it checked clean, and the failure left `lazy` at the `collect`.
    let src = "def lazy(xs: list[int]) -> list[int]:\n    \
               it = xs.iter().map(lambda v: check(v)?) else e -> xs.iter()\n    \
               return it.collect()\n\n\
               pub def main() uses io:\n    io.print(lazy([1, -3]))\n";
    let (codes, _) = yag(src);
    assert!(
        !codes.is_empty() && codes.iter().all(|c| c == "E201"),
        "{codes:?}"
    );
}

#[test]
fn a_handler_on_the_pull_sees_the_failure_of_the_closure_the_iterator_holds() {
    let src = "def mapped(xs: list[int]) -> list[int]:\n    \
               it = xs.iter().map(lambda v: check(v)?)\n    \
               return it.collect() else e -> [e.code]\n\n\
               def chained(xs: list[int]) -> int:\n    \
               return xs.iter().map(lambda v: check(v)?).filter(lambda v: v > 1).sum() else e -> e.code\n\n\
               def bound(xs: list[int]) -> str:\n    \
               r: Result[list[int], Bad] = xs.iter().take_while(lambda v: check(v)? < 10).collect()\n    \
               match r:\n        case Ok(value=v):\n            return f\"ok {v}\"\n        \
               case Err(error=e):\n            return f\"bad {e.code}\"\n\n\
               def zipped(xs: list[int]) -> list[int]:\n    \
               a = xs.iter().map(lambda v: check(v)?)\n    \
               b = xs.iter().filter(lambda v: check(v - 1)? > 0)\n    \
               return a.zip(b).map(lambda p: p[0] + p[1]).collect() else e -> [e.code]\n\n\
               def flat(xs: list[int]) -> list[int]:\n    \
               return xs.iter().flat_map(lambda v: [check(v)?, v]).collect() else e -> [e.code]\n\n\
               def acc(xs: list[int]) -> list[int]:\n    \
               return itertools.accumulate(xs, lambda a, b: a + check(b)?).collect() else e -> [e.code]\n\n\
               pub def main() uses io:\n    \
               for xs in [[1, 2, 3], [1, -3, 2]]:\n        \
               io.print(f\"{mapped(xs)} {chained(xs)} {bound(xs)} {zipped(xs)} {flat(xs)} {acc(xs)}\")\n";
    let (codes, text) = yag(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(text.contains("= try std.iter.ops.collect["), "{text}");
    assert!(!text.contains("try std.iter.ops.map["), "{text}");
    assert_eq!(
        run(src),
        "[1, 2, 3] 5 ok [1, 2, 3] [3, 5] [1, 1, 2, 2, 3, 3] [1, 3, 6]\n\
         [-3] -3 bad -3 [-4] [-3] [-3]\n"
    );
}

#[test]
fn a_bare_pull_passes_the_failure_up() {
    // `collect`, a `for` loop, `next`, and a function the iterator is passed to.
    for body in [
        "    return xs.iter().map(lambda v: check(v)?).collect()\n",
        "    t = 0\n    for v in xs.iter().filter(lambda v: check(v)? > 0):\n        t += v\n    \
         return [t]\n",
        "    it = xs.iter().map(lambda v: check(v)?)\n    v = it.next()\n    return [v else 0]\n",
        "    return consume(xs.iter().map(lambda v: check(v)?))\n",
    ] {
        let fun = |ret: &str| {
            format!(
                "def consume(it: iter[int]) -> list[int]:\n    return it.collect()\n\n\
                 def f(xs: list[int]) -> list[int]{ret}:\n{body}"
            )
        };
        assert!(yag(&fun(" fail Bad")).0.is_empty(), "{body}");
        assert_eq!(yag(&fun("")).0, ["E310"], "{body}");
    }
    let src = "def f(xs: list[int]) -> int fail Bad:\n    t = 0\n    \
               for v in xs.iter().map(lambda v: check(v)?):\n        t += v\n    return t\n\n\
               pub def main() uses io:\n    \
               io.print(f\"{f([1, 2]) else e -> e.code} {f([1, -2]) else e -> e.code}\")\n";
    assert_eq!(run(src), "3 -2\n");
}

#[test]
fn a_user_function_that_returns_an_iterator_is_fallible_at_the_call_and_at_the_pull() {
    let mymap = "def mymap(it: iter[int], f: Callable[[int], int]) -> iter[int]:\n    \
                 return it.map(f)\n\n";
    // Unhandled at both: one error for the closure's one raise.
    let bare = format!(
        "{mymap}def f(xs: list[int]) -> list[int]:\n    \
         it = mymap(xs.iter(), lambda v: check(v)?)\n    return it.collect()\n"
    );
    assert_eq!(yag(&bare).0, ["E310"]);
    // Handling the call does not handle the pull of the iterator it returned.
    let half = format!(
        "{mymap}def f(xs: list[int]) -> list[int]:\n    \
         it = mymap(xs.iter(), lambda v: check(v)?) else e -> xs.iter()\n    return it.collect()\n"
    );
    assert_eq!(yag(&half).0, ["E310"]);
}
