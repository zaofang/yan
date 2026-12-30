//! A `par` comprehension reaches Yan Core as a call of `std.sched.par_map` whose closure is the
//! body (RFC 0145 D3, #2344 item 1), so the check of a `par` argument covers it (R1292).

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

#[test]
fn a_par_comprehension_is_a_par_map_call_with_a_par_closure() {
    let src = "def f(xs: list[int]) -> list[int]:\n    return par [x + 1 for x in xs]\n";
    let (codes, core) = checked(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(core.contains("par Fn(let i64) -> i64 = fn ["), "{core}");
    assert!(
        core.contains("std.sched.par_map[i64, i64](let xs, let _f"),
        "{core}"
    );
    let conc = src.replace("par [", "par concurrent [");
    assert!(
        checked(&conc)
            .1
            .contains("std.sched.par_map_concurrent[i64, i64]")
    );
}

#[test]
fn a_par_comprehension_reading_a_cell_is_e417() {
    let src = "def f(c: Cell[int], xs: list[int]) -> list[int]:\n    return par [c.get() + x for x in xs]\n";
    assert_eq!(checked(src).0, ["E417"]);
    let plain = src.replace("par [", "[");
    assert!(checked(&plain).0.is_empty());
}

#[test]
fn a_par_comprehension_writing_an_outer_list_is_e417() {
    let src = "def f(xs: list[int]) -> list[int]:\n    ys: list[int] = []\n    \
               zs = par [ys.append(x) for x in xs]\n    return ys\n";
    let (codes, core) = checked(src);
    assert!(codes.contains(&"E417".to_owned()), "{codes:?}");
    assert!(core.contains("fn [inout ys]"), "{core}");
}

#[test]
fn a_par_comprehension_calling_a_non_par_callable_is_e716() {
    let src = "def f(xs: list[int], g: Callable[[int], int]) -> list[int]:\n    \
               return par [g(x) for x in xs]\n";
    assert_eq!(checked(src).0, ["E716"]);
    let par = src.replace("g: Callable", "g: par Callable");
    assert!(checked(&par).0.is_empty());
}

#[test]
fn a_condition_drops_the_none_results_in_order() {
    let src = "def f(xs: list[int]) -> list[int]:\n    return par [x * 2 for x in xs if x > 1]\n";
    let (codes, core) = checked(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(
        core.contains("std.sched.par_map[i64, Option[i64]]"),
        "{core}"
    );
    assert!(core.contains("std.sched.drop_none[i64](sink _t"), "{core}");
}

#[test]
fn set_dict_and_tuple_target_forms_check() {
    for c in [
        "s = par {x % 2 for x in xs}",
        "d = par {x: x * x for x in xs if x > 0}",
        "ps = par [a + b for a, b in [(1, 2), (3, 4)]]",
        "rs = par [i for i in range(3)]",
        "cs = par [c for c in \"ab\"]",
    ] {
        let src = format!("def f(xs: list[int]) -> None:\n    {c}\n");
        assert!(checked(&src).0.is_empty(), "{c}: {:?}", checked(&src).0);
    }
}

/// Law 1 (16.5): raise prints the call as the `par` comprehension it was written as.
#[test]
fn raise_prints_the_par_comprehension() {
    let src = "def f(xs: list[int]) -> list[int]:\n    return par [x + 1 for x in xs if x > 1]\n\n\
               def g(xs: list[int]) -> list[int]:\n    ys = par concurrent [x * 2 for x in xs]\n    \
               return ys\n";
    let (m, _) = yan_yag::parse("t.yag", src, false);
    let (y, table, d) = elaborate_in("t.yag", src, &m.expect("parses"), Options::default(), None)
        .expect("supported");
    assert!(
        d.iter().all(|d| d.severity != yan_diag::Severity::Error),
        "{d:?}"
    );
    let r = yan_hir::raise::raise(&y, &table, &StdInfo).expect("raises");
    let text = yan_yag::print(&yan_yag::resugar(r.module).expect("in the Yan Agent subset"));
    assert!(
        text.contains("return par [x + 1 for x in xs if x > 1]"),
        "{text}"
    );
    assert!(
        text.contains("ys = par concurrent [x * 2 for x in xs]"),
        "{text}"
    );
}
