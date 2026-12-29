//! An unsafe operation outside every `unsafe` block is E903 in Yan Core as in the surfaces
//! (#4584): a call of an extern item marked `unsafe` (12.1), of an `unsafe fn` (R1012) and of an
//! unsafe method (R1289), a `Ptr` dereference and `asm` (3, 12.9). The body of an `unsafe fn` is
//! no `unsafe` block (R1013). Inside one, nested blocks, branches, join points and the bodies of
//! closures written there included, each is clean; a safe extern item and a safe method are
//! clean anywhere.

use crate::check;

const ITEMS: &str = "module t
unsafe extern \"C\" lib c link \"c\" {
    unsafe fn abs(x: i32) -> i32
    safe fn labs(x: i64) -> i64
}
record P { x: i64 }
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
";

/// The first line of `body` (`ITEMS` ends on line 27).
const FIRST: u32 = 28;

/// `(line, column)` of each E903 of the module `ITEMS` and then `body`; no other error.
fn e903(body: &str) -> Vec<(u32, u32)> {
    let src = format!("{ITEMS}{body}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    let ds = check("t.yir", &src, &m.unwrap());
    let others: Vec<_> = (ds.iter())
        .filter(|d| d.code.starts_with('E') && d.code != "E903")
        .map(|d| d.render_line(None))
        .collect();
    assert!(others.is_empty(), "{others:?}");
    ds.into_iter()
        .filter(|d| d.code == "E903")
        .map(|d| (d.span.line, d.span.col))
        .collect()
}

/// Each unsafe operation, in `main` from line `FIRST + 2`.
const OPS: &str = "        let a: i32 = abs(cap c, let -3)
        let b: i64 = first(let p)
        let d: i64 = P.poke(let q)
        let e: i64 = std.ptr.read[i64](let p)
        std.ptr.write[i64](let p, let 1)
        var x: u64 = 1
        asm(\"mov {0}, {0}\", inout(reg) x)
";

fn main_with(body: &str) -> String {
    format!(
        "fn main(cap c: C, let p: Ptr[i64]) -> Unit {{\n    let q: P = P {{ x: 1 }}\n{body}    ret ()\n}}\n"
    )
}

#[test]
fn each_unsafe_operation_outside_unsafe() {
    let got = e903(&main_with(OPS));
    let line = |k: u32| FIRST + 2 + k;
    let want = vec![
        (line(0), 22),
        (line(1), 22),
        (line(2), 22),
        (line(3), 22),
        (line(4), 9),
        (line(6), 9),
    ];
    assert_eq!(got, want);
}

#[test]
fn each_unsafe_operation_inside_unsafe() {
    let body = format!("    unsafe {{\n{OPS}    }}\n");
    assert_eq!(e903(&main_with(&body)), vec![]);
}

#[test]
fn safe_items_need_no_block() {
    let body = "        let a: i64 = labs(cap c, let -3)
        let d: i64 = P.peek(let q)
        let e: Addr = std.ptr.addr[i64](let p)
";
    assert_eq!(e903(&main_with(body)), vec![]);
}

#[test]
fn unsafe_fn_body_is_no_block() {
    let body = "unsafe fn second(cap c: C, let p: Ptr[i64]) -> i64 {
    let a: i32 = abs(cap c, let -3)
    let b: i64 = std.ptr.read[i64](let p)
    let q: P = P { x: 1 }
    let d: i64 = P.poke(let q)
    unsafe {
        let e: i64 = first(let p)
    }
    let f: i64 = first(let p)
    ret f
}
";
    let l = |k: u32| FIRST + k;
    assert_eq!(
        e903(body),
        vec![(l(1), 18), (l(2), 18), (l(4), 18), (l(8), 18)]
    );
}

#[test]
fn nested_blocks_branches_and_join_points() {
    let body = "    unsafe {
        unsafe {
            let a: i32 = abs(cap c, let -3)
        }
        let b: i64 = first(let p)
        let t: bool = true
        jp k(sink v: i64) {
            let w: i64 = first(let p)
        }
        if t {
            let d: i64 = P.poke(let q)
            jump k(d)
        } else {
            jump k(0)
        }
    }
    let e: i64 = first(let p)
";
    assert_eq!(e903(&main_with(body)), vec![(FIRST + 18, 18)]);
}

#[test]
fn closures_are_in_the_block_they_are_written_in() {
    let body = "    unsafe {
        let f: Fn(let i64) -> i64 = fn [let p](let n: i64) -> i64 {
            let v: i64 = first(let p)
            ret v
        }
        let a: i64 = f(let 1)
    }
    let g: Fn(let i64) -> i64 = fn [let p](let n: i64) -> i64 {
        let v: i64 = first(let p)
        ret v
    }
    let b: i64 = g(let 1)
";
    assert_eq!(e903(&main_with(body)), vec![(FIRST + 10, 22)]);
}
