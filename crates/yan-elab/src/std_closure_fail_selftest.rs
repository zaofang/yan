//! A std call that takes a failing closure is fallible at that call, as a user function is
//! (R1173, #2650): `else`, `try` and a `Result` binding see the closure's failure.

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
fn else_on_sorted_sees_a_failing_key() {
    let src = "def handled(xs: list[int]) -> list[int]:\n    \
               return sorted(xs, key=lambda v: check(v)?) else e -> [e.code]\n\n\
               pub def main() uses io:\n    io.print(f\"{handled([3, 1, 2])}\")\n";
    let (codes, text) = yag(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(text.contains("= try std.prelude.sorted["), "{text}");
    assert_eq!(run(src), "[1, 2, 3]\n");
}

#[test]
fn a_result_binding_of_sorted_sees_a_failing_key() {
    let src = "def bound(xs: list[int]) -> int:\n    \
               r: Result[list[int], Bad] = sorted(xs, key=lambda v: check(v)?)\n    \
               match r:\n        case Ok(value=v):\n            return len(v)\n        \
               case Err(error=e):\n            return e.code\n\n\
               pub def main() uses io:\n    io.print(f\"{bound([3, 1, 2])}\")\n";
    let (codes, text) = yag(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(
        text.contains("Result[List[i64], Bad] = try std.prelude.sorted["),
        "{text}"
    );
    assert_eq!(run(src), "3\n");
}

#[test]
fn try_on_sorted_sees_a_failing_key() {
    let src = "type Bad = { code: int }\n\n\
               check(x: int) -> int fail Bad =\n  if x < 0\n    fail Bad(code: x)\n  x\n\n\
               tried(xs: List[int]) -> str =\n  let r = try sorted(xs, key: v -> check(v)?)\n  \
               match r\n    Ok(v) -> \"ok \\(v)\"\n    Err(e) -> \"bad \\(e.code)\"\n\n\
               main() uses io =\n  io.print(tried([3, 1, 2]))\n";
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let opts = Options {
        yn: true,
        ..Options::default()
    };
    let (m, d) = elaborate("t.yn", src, &h, opts).expect("supported");
    assert!(d.iter().all(|d| !d.code.starts_with('E')), "{d:?}");
    let checked = yan_check::check("t.yn", src, &m);
    assert!(checked.is_empty(), "{checked:?}");
    let text = yan_core::print(&m);
    assert!(
        text.contains("Result[List[i64], Bad] = try std.prelude.sorted["),
        "{text}"
    );
}

#[test]
fn else_on_list_sort_sees_a_failing_key() {
    let src = "def sorts(xs: list[int]) -> list[int]:\n    ys = xs\n    \
               ys.sort(key=lambda v: check(v)?) else e -> ys.append(e.code)\n    return ys\n\n\
               pub def main() uses io:\n    io.print(f\"{sorts([3, 1, 2])}\")\n";
    let (codes, text) = yag(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(text.contains("= try std.list.sort["), "{text}");
    assert_eq!(run(src), "[1, 2, 3]\n");
}

#[test]
fn next_pulls_a_failing_adapter_so_its_else_sees_the_failure() {
    // `next` takes the iterator that holds the closure, so it is the fallible call: its `else`
    // handles the closure's failure, and a bare `next` passes it up.
    let bare = |ret: &str| {
        format!(
            "def first(xs: list[int]) -> int{ret}:\n    \
             it = xs.iter().map(lambda v: check(v)?)\n    v = it.next()\n    return v else 7\n\n\
             pub def main() uses io:\n    io.print(\"x\")\n"
        )
    };
    assert!(yag(&bare(" fail Bad")).0.is_empty());
    assert_eq!(yag(&bare("")).0, ["E310"]);
    let src = "def first(xs: list[int]) -> int:\n    \
               it = xs.iter().map(lambda v: check(v)?)\n    \
               v = it.next() else e -> e.code\n    return v else 7\n\n\
               pub def main() uses io:\n    \
               io.print(f\"{first([5])} {first([])} {first([-4, 1])}\")\n";
    let (codes, text) = yag(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(text.contains("= try std.iter.ops.next["), "{text}");
    assert_eq!(run(src), "5 7 -4\n");
}

#[test]
fn max_over_an_iterable_sees_a_failing_key_and_default_handles_only_empty() {
    let src = "def big(xs: list[int]) -> int:\n    \
               return max(xs, key=lambda v: check(v)?) else e -> e.code\n\n\
               def small(xs: list[int]) -> int fail Bad:\n    \
               return min(xs, key=lambda v: check(v)?, default=0)\n\n\
               pub def main() uses io:\n    \
               io.print(f\"{big([1, 3, 2])} {small([]) else e -> -1} {small([2, 1]) else e -> -1}\")\n";
    assert_eq!(run(src), "3 0 1\n");
    // `default` is not a handler of the key's failure.
    let lost = "def small(xs: list[int]) -> int:\n    \
                return min(xs, key=lambda v: check(v)?, default=0)\n";
    assert_eq!(yag(lost).0, ["E310"]);
}

#[test]
fn a_std_call_with_a_closure_that_cannot_fail_stays_infallible() {
    let src = "def plain(xs: list[int]) -> list[int]:\n    \
               return sorted(xs, key=lambda v: -v) else e -> []\n";
    let (codes, _) = yag(src);
    assert!(
        !codes.is_empty() && codes.iter().all(|c| c == "E201"),
        "{codes:?}"
    );
}

#[test]
fn a_handler_on_min_with_default_sees_a_failing_key() {
    // `else`, a `Result` binding and `?` on the whole call see the key's failure; `default`
    // stands in for an empty iterable only (#2662 item 1).
    let src = "def small(xs: list[int]) -> int:\n    \
               return min(xs, key=lambda v: check(v)?, default=0) else e -> e.code\n\n\
               def big(xs: list[int]) -> str:\n    \
               r: Result[int, Bad] = max(xs, key=lambda v: check(v)?, default=-1)\n    \
               match r:\n        case Ok(value=v):\n            return f\"ok {v}\"\n        \
               case Err(error=e):\n            return f\"bad {e.code}\"\n\n\
               def passed(xs: list[int]) -> int fail Bad:\n    \
               return min(xs, key=lambda v: check(v)?, default=7)\n\n\
               pub def main() uses io:\n    \
               io.print(f\"{small([3, 1])} {small([])} {small([3, -2])}\")\n    \
               io.print(f\"{big([3, 1])} {big([])} {big([3, -2])}\")\n    \
               io.print(f\"{passed([]) else e -> 0} {passed([-5]) else e -> e.code}\")\n";
    assert_eq!(run(src), "1 0 -2\nok 3 ok -1 bad -2\n7 -5\n");
    // A key that cannot fail keeps the plain lowering, and its handler is E201.
    let plain = "def small(xs: list[int]) -> int:\n    \
                 return min(xs, key=lambda v: -v, default=0) else e -> 1\n";
    let (codes, _) = yag(plain);
    assert!(
        !codes.is_empty() && codes.iter().all(|c| c == "E201"),
        "{codes:?}"
    );
}
