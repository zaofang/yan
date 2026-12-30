//! A streaming `par for` reaches Yan Core as a call of `std.sched.par_each` whose closure is the
//! body (RFC 0145 D4, #2740), so the check of a `par` argument covers it (R1292).

use super::*;

/// The error codes of lowering and checking `src`, and its Yan Core text.
fn checked(src: &str) -> (Vec<String>, String) {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (m, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("elaborates");
    let checked = yan_check::check("t.yag", src, &m);
    let codes = d
        .iter()
        .chain(&checked)
        .filter(|d| d.severity == yan_diag::Severity::Error)
        .map(|d| d.code.clone())
        .collect();
    (codes, yan_core::print(&m))
}

/// The Yan Core text of `src`'s first function, without the std bodies after it.
fn own(core: &str) -> &str {
    core.split("\n}\n").next().unwrap_or(core)
}

#[test]
fn a_streaming_par_for_is_a_par_each_call_with_a_par_closure() {
    let src = "def f(xs: list[int]) uses io:\n    par for x in xs:\n        io.print(f\"{x}\")\n";
    let (codes, core) = checked(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(
        core.contains("par Fn(let i64) -> Unit = fn [let io]"),
        "{core}"
    );
    assert!(core.contains("std.list.iter[i64](let xs)"), "{core}");
    assert!(core.contains("std.sched.par_each[i64](let _t"), "{core}");
    assert!(!own(&core).contains("loop '"), "{core}");
    let limited = src.replace("par for", "par(limit=2) for");
    assert!(checked(&limited).1.contains(", let 2, let _f"));
    let conc = "def f(xs: list[int]) uses io:\n    with sched = sequential():\n        \
                par concurrent for x in xs:\n            io.print(f\"{x}\")\n";
    let (codes, core) = checked(conc);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(
        core.contains("std.sched.par_each_concurrent[i64]"),
        "{core}"
    );
}

#[test]
fn an_iterator_is_pulled_as_it_is() {
    let src = "def f(xs: list[int]) uses io:\n    \
               par for x in xs.iter().map(lambda v: v + 1):\n        io.print(f\"{x}\")\n";
    let (codes, core) = checked(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(core.contains("std.iter.ops.map[i64, i64]"), "{core}");
    assert!(!own(&core).contains("std.list.new"), "{core}");
}

#[test]
fn a_streaming_par_for_reading_a_cell_or_writing_an_outer_var_is_e417() {
    let src = "def f(c: Cell[int], xs: list[int]) uses io:\n    par for x in xs:\n        \
               io.print(f\"{c.get() + x}\")\n";
    assert_eq!(checked(src).0, ["E417"]);
    assert!(checked(&src.replace("par for", "for")).0.is_empty());
    let src = "def f(xs: list[int]) -> int:\n    total = 0\n    par for x in xs:\n        \
               total += x\n    return total\n";
    let (codes, core) = checked(src);
    assert_eq!(codes, ["E417"]);
    assert!(core.contains("fn [inout total]"), "{core}");
}

#[test]
fn a_streaming_par_for_calling_a_non_par_callable_is_e716() {
    let src =
        "def f(xs: list[int], g: Callable[[int], None]):\n    par for x in xs:\n        g(x)\n";
    assert_eq!(checked(src).0, ["E716"]);
    let par = src.replace("g: Callable", "g: par Callable");
    assert!(checked(&par).0.is_empty());
}

#[test]
fn continue_ends_the_item_and_other_jumps_out_are_refused() {
    let src = "def f(xs: list[int]) uses io:\n    par for x in xs:\n        if x == 0:\n            \
               continue\n        io.print(f\"{x}\")\n";
    let (codes, core) = checked(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(core.contains("if _t"), "{core}");
    // A `continue` of a loop inside the body is that loop's own.
    let inner = "def f(xss: list[list[int]]) uses io:\n    par for xs in xss:\n        \
                 for x in xs:\n            if x == 0:\n                break\n            \
                 io.print(f\"{x}\")\n";
    assert!(checked(inner).0.is_empty());
    for jump in ["break", "return"] {
        let src = src.replace("continue", jump);
        assert_eq!(checked(&src).0, ["E730"], "{jump}");
    }
}

#[test]
fn a_name_the_body_binds_is_not_visible_after_the_loop() {
    let src = "def f(xs: list[int]) uses io:\n    par for x in xs:\n        y = x * 2\n        \
               io.print(f\"{y}\")\n    io.print(f\"{y}\")\n";
    assert_eq!(checked(src).0, ["E200"]);
}
