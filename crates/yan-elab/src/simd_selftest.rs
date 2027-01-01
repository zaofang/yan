//! `Vec[N, S]` and `std.simd` (11.3, RFC 0264): what is refused, and what each refusal says.

use super::*;

fn refusals(src: &str, yn: bool) -> Vec<String> {
    let opts = Options {
        yn,
        ..Options::default()
    };
    let (h, d) = if yn {
        let (ast, d) = yan_yn::parse("t.yn", src);
        assert!(d.is_empty(), "{d:?}");
        yan_yn::lower("t.yn", src, &ast).expect("lowers")
    } else {
        let (m, d) = yan_yag::parse("t.yag", src, false);
        (m.expect("parses"), d)
    };
    assert!(d.is_empty(), "{d:?}");
    let d = match elaborate("t.yn", src, &h, opts) {
        Ok((_, d)) => d,
        Err(e) => return vec![format!("{} {}", e.code.unwrap_or("E017"), e.what)],
    };
    d.into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| format!("{} {}", d.code, d.message))
        .collect()
}

/// The one refusal of `e` where `a` has four `int` lanes and `b` has eight.
fn of(e: &str) -> String {
    let src =
        format!("f(a: Vec[4, int], b: Vec[8, int], i: int) =\n  let x = {e}\n\nmain() = ()\n");
    let d = refusals(&src, true);
    assert_eq!(d.len(), 1, "{e}: {d:?}");
    d[0].clone()
}

#[test]
fn a_vector_has_lanes_of_one_scalar_type() {
    for t in [
        "Vec[3, int]",
        "Vec[128, int]",
        "Vec[4, str]",
        "Vec[4, bigint]",
        "Vec[4, i128]",
    ] {
        let d = refusals(&format!("f(a: {t}) = ()\n\nmain() = ()\n"), true);
        assert!(
            d.len() == 1 && d[0].starts_with("E201 a `Vec` has 2, 4"),
            "{t}: {d:?}"
        );
    }
    for t in ["bool", "float", "u8", "i64", "f32"] {
        let d = refusals(&format!("f(a: Vec[64, {t}]) = ()\n\nmain() = ()\n"), true);
        assert!(d.is_empty(), "{t}: {d:?}");
    }
}

#[test]
fn a_lane_number_is_a_literal_below_the_count() {
    let below = "E201 a `Vec[4, int]` is indexed by a literal below 4";
    for e in [
        "a[4]",
        "a[i]",
        "a.with_lane(4, 1)",
        "a.with_lane(i, 1)",
        "a.shuffle([0, 4])",
    ] {
        assert_eq!(of(e), below, "{e}");
    }
    assert_eq!(
        of("a.shuffle([0, 1, 2])"),
        "E201 a vector has 2, 4, 8, 16, 32 or 64 lanes, not 3"
    );
    assert!(of("a.shuffle(a)").contains("list literal"));
}

#[test]
fn vectors_of_two_types_do_not_mix() {
    assert!(of("a + b").starts_with("E201"));
    assert!(of("a + 1").starts_with("E201"));
    assert!(of("a == b").starts_with("E201"));
    assert!(of("a.eq(b)").starts_with("E201"));
    assert!(of("a.min(b)").starts_with("E201"));
    assert!(of("a < a").starts_with("E221"));
    assert!(of("-a.eq(a)").starts_with("E201"));
}

#[test]
fn a_method_and_a_function_that_do_not_exist_are_named() {
    assert_eq!(
        of("a.foo(1)"),
        "E200 a `Vec[4, int]` has no method `foo` of 1 arguments"
    );
    assert_eq!(
        of("a.any()"),
        "E200 a `Vec[4, int]` has no method `any` of 0 arguments"
    );
    assert!(of("simd.foo(1)").starts_with("E200 `std.simd` has"));
}

#[test]
fn the_type_of_a_vector_comes_from_where_it_stands() {
    assert!(of("simd.splat(1)").starts_with("E241 annotate the vector type"));
    assert!(of("simd.load([1, 2], 0)").starts_with("E241 annotate the vector type"));
}

#[test]
fn yan_agent_has_no_vectors() {
    let src = "def f(a: Vec[4, int]) -> int:\n    return 1\n";
    let d = refusals(src, false);
    assert!(d.len() == 1 && d[0].starts_with("E017"), "{d:?}");
}

#[test]
fn a_type_of_the_module_by_that_name_is_its_own() {
    for src in [
        "type Vec = { xs: List[int] }\n\nf(v: Vec) -> int = v.xs.len()\n\nmain() = ()\n",
        "type Vec[n: Nat, T] = { xs: List[T] }\n\nf(v: Vec[3, int]) -> int = v.xs.len()\n\nmain() = ()\n",
    ] {
        assert_eq!(refusals(src, true), Vec::<String>::new());
    }
}
