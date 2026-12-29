//! An `unsafe fn` is not a value in Yan Core as in the surfaces (R1016, #4587): a module
//! function, an impl method or a trait signature marked `unsafe`, named anywhere but the callee
//! of a call, is E912 at the name, inside `unsafe` too. A call stays legal, and a binding that
//! shadows the name is the binding's. An impl defines a trait's `unsafe` signature with an
//! `unsafe` method and its safe one with a safe method (R1289): each mismatch is E298 at the
//! method's name, as is a method the trait does not declare, whatever its `unsafe` (R1216).

use crate::check;

const ITEMS: &str = "module t
record P { x: i64 }
record H { f: Fn(let Ptr[i64]) -> i64 }
trait Raw {
    unsafe fn poke(let self: Self) -> i64
    fn peek(let self: Self) -> i64
}
impl Raw for P {
    unsafe fn poke(let self: P) -> i64 {
        let v: i64 = self.x
        ret v
    }
    fn peek(let self: P) -> i64 {
        let v: i64 = self.x
        ret v
    }
}
unsafe fn first(let p: Ptr[i64]) -> i64 {
    var r: i64 = 0
    unsafe {
        r = std.ptr.read[i64](let p)
    }
    ret r
}
fn take(let f: Fn(let Ptr[i64]) -> i64) -> Unit {
    ret ()
}
fn safe(let p: Ptr[i64]) -> i64 {
    ret 0
}
";

/// The first line after `ITEMS` (which ends on line 30).
const FIRST: u32 = 31;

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

fn e912(body: &str) -> Vec<(u32, u32)> {
    at("E912", body)
}

#[test]
fn an_unsafe_fn_named_as_a_value_at_each_position() {
    let body = "fn main(let p: Ptr[i64]) -> Fn(let Ptr[i64]) -> i64 {
    let a: Fn(let Ptr[i64]) -> i64 = first
    let b: Fn(let Ptr[i64]) -> i64 = copy first
    take(let first)
    let h: H = H { f: first }
    let c: Fn() -> Unit = fn [let first] () -> Unit {
        ret ()
    }
    let d: Fn() -> Unit = fn [] () -> Unit {
        let e: Fn(let Ptr[i64]) -> i64 = first
        ret ()
    }
    jp k(sink g: Fn(let Ptr[i64]) -> i64) {
        ret first
    }
    jump k(first)
}
";
    let l = |k: u32| FIRST + k;
    let want = vec![
        (l(1), 38),
        (l(2), 43),
        (l(3), 14),
        (l(4), 23),
        // A capture is reported at its first token, its convention.
        (l(5), 31),
        (l(9), 42),
        (l(13), 13),
        (l(15), 12),
    ];
    assert_eq!(e912(body), want);
}

#[test]
fn qualified_and_method_paths_as_values() {
    let body = "fn main() -> Unit {
    let a: Fn(let Ptr[i64]) -> i64 = t.first
    let b: Fn(let P) -> i64 = P.poke
    let c: Fn(let P) -> i64 = Raw.poke
    let d: Fn(let P) -> i64 = P.peek
    let e: Fn(let P) -> i64 = Raw.peek
    ret ()
}
";
    let l = |k: u32| FIRST + k;
    assert_eq!(e912(body), vec![(l(1), 38), (l(2), 31), (l(3), 31)]);
}

#[test]
fn inside_unsafe_a_value_is_still_no_value() {
    let body = "fn main() -> Unit {
    unsafe {
        let a: Fn(let Ptr[i64]) -> i64 = first
    }
    ret ()
}
";
    assert_eq!(e912(body), vec![(FIRST + 2, 42)]);
}

#[test]
fn calls_safe_values_and_shadowing_bindings_are_clean() {
    let body = "fn main(let p: Ptr[i64]) -> i64 {
    var r: i64 = 0
    let q: P = P { x: 1 }
    unsafe {
        r = first(let p)
        let s: i64 = P.poke(let q)
        let u: i64 = Raw.poke(let q)
    }
    let a: Fn(let Ptr[i64]) -> i64 = safe
    take(let safe)
    let first: i64 = 2
    let b: i64 = first
    ret r
}
";
    assert_eq!(e912(body), vec![]);
    assert_eq!(at("E903", body), vec![]);
}

#[test]
fn impl_unsafe_differs_from_the_trait_both_ways() {
    let body = "trait Seal {
    unsafe fn tag(let self: Self) -> i64
    fn size(let self: Self) -> i64
}
impl Seal for H {
    fn tag(let self: H) -> i64 {
        ret 1
    }
    unsafe fn size(let self: H) -> i64 {
        ret 2
    }
}
";
    let l = |k: u32| FIRST + k;
    assert_eq!(at("E298", body), vec![(l(5), 8), (l(8), 15)]);
    let src = format!("{ITEMS}{body}");
    let (m, _) = yan_core::parse("t.yir", &src);
    let ds = check("t.yir", &src, &m.unwrap());
    let msgs: Vec<_> = (ds.iter().filter(|d| d.code == "E298"))
        .map(|d| (d.message.as_str(), d.labels.len()))
        .collect();
    assert_eq!(
        msgs,
        [
            (
                "`tag` is `unsafe` in `Seal`, so its definition is `unsafe` too",
                1
            ),
            (
                "`size` is not `unsafe` in `Seal`, so its definition is not `unsafe`",
                1
            ),
        ]
    );
}

#[test]
fn a_matching_impl_is_clean_and_an_added_method_is_e298_once() {
    assert_eq!(at("E298", ""), vec![]);
    let body = "trait Seal {
    fn size(let self: Self) -> i64
}
impl Seal for H {
    fn size(let self: H) -> i64 {
        ret 2
    }
    unsafe fn extra(let self: H) -> i64 {
        ret 3
    }
}
";
    assert_eq!(at("E298", body), vec![(FIRST + 7, 15)]);
}
