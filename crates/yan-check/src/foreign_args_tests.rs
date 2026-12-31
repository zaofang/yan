//! An extern call is checked against its item's signature (#4577): too few or too many
//! arguments are E202, an argument of another type, an integer literal its parameter's type does
//! not hold (R656) and a non-function at a callback are E201 at the argument, a binding of
//! another type than the item's result is E201 and a discarded result E312, as the surfaces
//! report it (8.1); a bound count is never written and a C variadic
//! takes more arguments, and well-typed calls, list arguments at views among them, are clean.

use crate::check;

const EXTERN: &str = "module t
unsafe extern \"C\" lib c link \"c\" {
    unsafe fn f(x: i32) -> i32
    safe fn g(s: CStr, k: u8) -> Ptr[Unit] uses none
    unsafe fn memcpy(dst: MutView[u8], src: View[u8], n: u64 = len(dst, src)) -> Ptr[Unit]
    unsafe fn printf(fmt: CStr, ...) -> i32
    safe fn sort(xs: MutView[i32], cmp: scoped Fn(let i32, let i32) -> i32) -> Unit
}
fn cmp(let a: i32, let b: i32) -> i32 {
    ret a
}
";

/// `(code, line)` of each error of `main(cap c: C)` with `body` from line 14.
fn errors(body: &str) -> Vec<(String, u32)> {
    let src = format!(
        "{EXTERN}fn main(cap c: C) -> Unit {{\n    unsafe {{\n{body}    }}\n    ret ()\n}}\n"
    );
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line))
        .collect()
}

/// `code` at each of `lines`.
fn at(code: &str, lines: &[u32]) -> Vec<(String, u32)> {
    lines.iter().map(|l| (code.to_owned(), *l)).collect()
}

#[test]
fn arity() {
    let body = "        let a: i32 = f(cap c)
        let b: i32 = f(cap c, let 1, let 2)
        let p: Ptr[Unit] = g(let \"x\")
        let q: i32 = printf(cap c)
";
    let want = at("E202", &[14, 15, 16, 17]);
    assert_eq!(errors(body), want);
}

#[test]
fn argument_types() {
    let body = "        let s: Str = \"abc\"
        let w: i64 = 7
        let a: i32 = f(cap c, let s)
        let b: i32 = f(cap c, let w)
        let p: Ptr[Unit] = g(let s, let 1)
        var xs: List[i64] = std.list.new[i64]()
        var ys: List[u8] = std.list.new[u8]()
        let from: View[u8] = std.list.view[u8](let ys)
        let into: MutView[i64] = std.list.mut_view[i64](inout xs)
        let q: Ptr[Unit] = memcpy(cap c, let into, let from)
        let l: Ptr[Unit] = memcpy(cap c, inout xs, let from)
        var zs: List[i32] = std.list.new[i32]()
        let ordered: MutView[i32] = std.list.mut_view[i32](inout zs)
        sort(cap c, let ordered, let w)
";
    let want = at("E201", &[16, 17, 18, 23, 24, 27]);
    assert_eq!(errors(body), want);
}

#[test]
fn literal_fit() {
    let body = "        let a: i32 = f(cap c, let 3000000000)
        let p: Ptr[Unit] = g(let \"x\", let 256)
        let b: i32 = f(cap c, let 1.5)
        let d: i32 = f(cap c, let true)
";
    let want = at("E201", &[14, 15, 16, 17]);
    assert_eq!(errors(body), want);
}

#[test]
fn result_type() {
    let body = "        let a: Str = f(cap c, let 1)
        let p: i64 = g(let \"x\", let 1)
        f(cap c, let 1)
";
    assert_eq!(
        errors(body),
        [at("E201", &[14, 15]), at("E312", &[16])].concat()
    );
}

#[test]
fn well_typed_calls_are_clean() {
    let body = "        let n: i32 = 2
        let a: i32 = f(cap c, let n)
        let b: i32 = f(cap c, let -2147483648)
        let s: CStr = \"abc\"
        let p: Ptr[Unit] = g(let s, let 255)
        let r: Ptr[Unit] = g(let \"lit\", let 0)
        var xs: List[u8] = std.list.new[u8]()
        let ys: List[u8] = std.list.new[u8]()
        let from: View[u8] = std.list.view[u8](let ys)
        let into: MutView[u8] = std.list.mut_view[u8](inout xs)
        let q: Ptr[Unit] = memcpy(cap c, let into, let from)
        let t: i32 = printf(cap c, let \"%d %s\", let n, let s)
        var zs: List[i32] = std.list.new[i32]()
        let k: Fn(let i32, let i32) -> i32 = fn [](let x: i32, let y: i32) -> i32 {
            let z: i32 = cmp(let x, let y)
            ret z
        }
        let ordered: MutView[i32] = std.list.mut_view[i32](inout zs)
        sort(cap c, let ordered, let k)
";
    assert_eq!(errors(body), at("E201", &[]));
}
