//! An extern item named as a value in Yan Core (12.1, #4590). The surfaces name one as the
//! closure that calls it, so an item marked `unsafe` is E903 at the name outside `unsafe`; Yan
//! Core reports the same at a bare name, in every position a value is read. An extern item is no
//! `unsafe fn` (R1016), so it is never E912. Where that call would be legal, inside `unsafe` or
//! for a `safe` item, no backend makes a function value of a bare name yet: E017 at the name. A
//! call stays legal, and a binding that shadows the name is the binding's.

use crate::check;

const ITEMS: &str = "module t
unsafe extern \"C\" lib c link \"c\" {
    unsafe fn abs(x: i32) -> i32
    safe fn labs(x: i64) -> i64
}
record H { f: Fn(let i32) -> i32 }
fn take(let f: Fn(let i32) -> i32) -> Unit {
    ret ()
}
";

/// `(line, column)` of each diagnostic of `code` in the module `ITEMS` and then `body`.
fn at(code: &str, body: &str) -> Vec<(u32, u32)> {
    let src = format!("{ITEMS}{body}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    (check("t.yir", &src, &m.unwrap()).into_iter())
        .filter(|d| d.code == code)
        .map(|d| (d.span.line, d.span.col))
        .collect()
}

/// The line `k` lines into the body.
fn l(k: u32) -> u32 {
    ITEMS.lines().count() as u32 + 1 + k
}

/// A body naming the extern item `n` as a value at each position: a binding, a copy, an
/// argument, a field, a closure's capture and body, a jump and a return.
fn positions(n: &str) -> String {
    format!(
        "fn main() -> Fn(let i32) -> i32 {{
    let a: Fn(let i32) -> i32 = {n}
    let b: Fn(let i32) -> i32 = copy {n}
    take(let {n})
    let h: H = H {{ f: {n} }}
    let c: Fn() -> Unit = fn [let {n}] () -> Unit {{
        ret ()
    }}
    let d: Fn() -> Unit = fn [] () -> Unit {{
        let e: Fn(let i32) -> i32 = {n}
        ret ()
    }}
    jp k(sink g: Fn(let i32) -> i32) {{
        ret {n}
    }}
    jump k({n})
}}
"
    )
}

/// The `(line, column)` of each name `positions` reads.
fn sites() -> Vec<(u32, u32)> {
    vec![
        (l(1), 33),
        (l(2), 38),
        (l(3), 14),
        (l(4), 23),
        // A capture is reported at its first token, its convention.
        (l(5), 31),
        (l(9), 37),
        (l(13), 13),
        (l(15), 12),
    ]
}

#[test]
fn an_unsafe_extern_item_as_a_value_outside_unsafe_is_e903_at_each_position() {
    let body = positions("abs");
    assert_eq!(at("E903", &body), sites());
    assert_eq!(at("E017", &body), vec![]);
    assert_eq!(at("E912", &body), vec![]);
    let src = format!("{ITEMS}{body}");
    let (m, _) = yan_core::parse("t.yir", &src);
    let ds = check("t.yir", &src, &m.unwrap());
    let d = ds.iter().find(|d| d.code == "E903").unwrap();
    assert_eq!(
        d.message,
        "`abs` is an unsafe extern function; call it inside `unsafe`"
    );
}

#[test]
fn a_qualified_unsafe_extern_item_as_a_value_is_e903() {
    let body = "fn main() -> Unit {
    let a: Fn(let i32) -> i32 = c.abs
    ret ()
}
";
    assert_eq!(at("E903", body), vec![(l(1), 33)]);
}

#[test]
fn a_safe_extern_item_as_a_value_is_e017_at_each_position() {
    let body = positions("labs");
    assert_eq!(at("E017", &body), sites());
    assert_eq!(at("E903", &body), vec![]);
    assert_eq!(at("E912", &body), vec![]);
    let src = format!("{ITEMS}{body}");
    let (m, _) = yan_core::parse("t.yir", &src);
    let ds = check("t.yir", &src, &m.unwrap());
    let d = ds.iter().find(|d| d.code == "E017").unwrap();
    assert_eq!(
        d.message,
        "the extern item `labs` as a value (write the closure that calls it): not supported by \
         this toolchain yet"
    );
}

#[test]
fn inside_unsafe_an_unsafe_extern_item_as_a_value_is_e017() {
    let body = "fn main() -> Unit {
    unsafe {
        let a: Fn(let i32) -> i32 = abs
        take(let abs)
        let d: Fn() -> Unit = fn [] () -> Unit {
            let e: Fn(let i32) -> i32 = abs
            ret ()
        }
    }
    ret ()
}
";
    assert_eq!(at("E017", body), vec![(l(2), 37), (l(3), 18), (l(5), 41)]);
    assert_eq!(at("E903", body), vec![]);
}

#[test]
fn calls_closures_that_call_and_shadowing_bindings_are_clean() {
    let body = "fn main(cap c: C, let x: i32, let y: i64) -> i64 {
    var r: i32 = 0
    unsafe {
        r = abs(cap c, let x)
    }
    let s: i64 = labs(cap c, let y)
    let f: Fn(let i32) -> i32 = fn [] (let v: i32) -> i32 {
        var w: i32 = 0
        unsafe {
            w = abs(cap c, let v)
        }
        ret w
    }
    let g: Fn(let i64) -> i64 = fn [] (let v: i64) -> i64 {
        let w: i64 = labs(cap c, let v)
        ret w
    }
    let abs: i64 = 2
    let b: i64 = abs
    ret s
}
";
    for code in ["E903", "E017", "E912"] {
        assert_eq!(at(code, body), vec![], "{code}");
    }
}
