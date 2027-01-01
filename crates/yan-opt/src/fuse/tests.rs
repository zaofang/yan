use super::module;

/// The module a source is after the pass, or `None` where nothing is fused.
fn fused(src: &str) -> Option<String> {
    let (m, d) = yan_core::parse("t.yir", src);
    assert!(d.is_empty(), "{d:?}\n{src}");
    let m = m.expect("parses");
    let bad = yan_check::check("t.yir", src, &m);
    assert!(bad.is_empty(), "{bad:?}\n{src}");
    let out = module(&m)?;
    let text = yan_core::print(&out);
    let bad = yan_check::check("t.yir", &text, &out);
    assert!(bad.is_empty(), "{bad:?}\n{text}");
    Some(text)
}

/// A function that fills `_c1` with `elem` of each `x` of `xs`, and then does `rest`.
fn filling(elem: &str, rest: &str) -> String {
    format!(
        "module t\n\nfn f(inout xs: List[i64], let k: i64) -> i64 {{
    var t: i64 = 0
    var _c1: List[i64] = std.list.new[i64]()
    var _i2: i64 = 0
    let _t3: i64 = std.list.len[i64](let xs)
    loop '_l4 {{
        let _t5: bool = ge_i64(let _i2, let _t3)
        if _t5 {{
            break '_l4
        }}
        let x: i64 = xs[_i2]
        _i2 = add_checked_i64(let _i2, let 1)
        {elem}
        std.list.append[i64](inout _c1, sink _t6)
    }}
    {rest}
    ret t
}}
"
    )
}

/// A loop over `_c1` that binds `y` and does `body`.
fn over(body: &str) -> String {
    format!(
        "var _i7: i64 = 0
    let _t8: i64 = std.list.len[i64](let _c1)
    loop '_l9 {{
        let _t10: bool = ge_i64(let _i7, let _t8)
        if _t10 {{
            break '_l9
        }}
        let y: i64 = _c1[_i7]
        _i7 = add_checked_i64(let _i7, let 1)
        {body}
    }}"
    )
}

const DOUBLE: &str = "let _t6: i64 = mul_checked_i64(let x, let 2)";

#[test]
fn a_loop_takes_each_element_where_it_is_computed() {
    let body = "if eq_i64(let y, let 4) {\n            continue '_l9\n        }";
    let body = body.replace(
        "if eq_i64(let y, let 4)",
        "let q: bool = eq_i64(let y, let 4)\n        if q",
    );
    let src = filling(
        DOUBLE,
        &over(&format!(
            "{body}\n        t = add_checked_i64(let t, let y)"
        )),
    );
    let out = fused(&src).expect("is fused");
    assert!(!out.contains("List[i64] = std.list.new"), "{out}");
    assert!(
        out.contains("let y: i64 = _t6") && out.contains("continue '_l4"),
        "{out}"
    );
}

#[test]
fn a_body_that_writes_what_the_elements_read_has_the_list() {
    let src = filling(DOUBLE, &over("std.list.append[i64](inout xs, sink y)"));
    assert_eq!(fused(&src), None);
}

#[test]
fn a_name_that_the_body_means_otherwise_is_renamed() {
    let src =
        filling(DOUBLE, &over("t = add_checked_i64(let k, let y)")).replace("x: i64", "k: i64");
    let src = src.replace("(let x,", "(let k,");
    let out = fused(&src).expect("is fused");
    assert!(out.contains("t = add_checked_i64(let k, let y)"), "{out}");
    assert!(!out.contains("let k: i64 = xs"), "{out}");
}

#[test]
fn a_sum_keeps_a_wide_total() {
    let sum = "let s: i64 = sum[i64](let _c1)\n    t = add_checked_i64(let t, let s)";
    let std = "\nfn sum[T: Type is Num](let xs: List[T]) -> T {
    let _t1: Iter[T] = std.list.iter[T](let xs)
    let _t2: T = std.iter.ops.sum[T](let _t1)
    ret _t2
}
";
    let out = fused(&(filling(DOUBLE, sum) + std)).expect("is fused");
    assert!(
        out.contains("add_checked_i128") && out.contains("checked_as_i128_i64"),
        "{out}"
    );
    assert!(!out.contains("List[i64] = std.list.new"), "{out}");
}

#[test]
fn a_sum_that_is_not_stds_has_the_list() {
    let sum = "let s: i64 = sum(let _c1)\n    t = add_checked_i64(let t, let s)";
    let own = "\nfn sum(let xs: List[i64]) -> i64 {\n    ret 3\n}\n";
    assert_eq!(fused(&(filling(DOUBLE, sum) + own)), None);
}

#[test]
fn an_element_that_may_fail_is_computed_before_the_loop() {
    let half = "\nfn half(let x: i64) -> i64 fail i64 {\n    ret x\n}\n";
    let src = filling(
        "let _t6: i64 = half(let x)?",
        &over("t = add_checked_i64(let t, let y)"),
    );
    let src = src.replace(") -> i64 {\n    var t", ") -> i64 fail i64 {\n    var t");
    assert_eq!(fused(&(src + half)), None);
}
