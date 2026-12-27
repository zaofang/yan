//! A binding of a closure value is checked as the closure it holds (R436, R1292): what a closure
//! lacks of Send, Sync and Freeze follows it through a copy, a `var` store, a join point, a loop's
//! back edge, a tuple or record and a closure that captures it (`closure_auto`).

use crate::check;

const PRELUDE: &str = "record Box { f: par Fn(let i64) -> i64 }
fn both(let f: par Fn(let i64) -> i64) -> i64 {
    par {
        { let a: i64 = f(let 1) }
        { let b: i64 = f(let 2) }
    }
    let c: i64 = add_checked_i64(let a, let b)
    ret c
}
fn one(let f: Fn(let i64) -> i64) -> i64 {
    let r: i64 = f(let 1)
    ret r
}
";

/// The errors of `src` after `PRELUDE`, each with its line counted from the first of `src`.
fn codes(src: &str) -> Vec<(String, u32)> {
    let src = format!("module t\n{PRELUDE}{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    let skip = 1 + PRELUDE.lines().count() as u32;
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line - skip))
        .collect()
}

fn at(code: &str, lines: &[u32]) -> Vec<(String, u32)> {
    lines.iter().map(|l| (code.to_owned(), *l)).collect()
}

/// `fn f(let c: Cell[i64], let k: bool)` that binds the closure `h` capturing `c` (not Sync)
/// and `g` capturing nothing, then runs `body`; its first line is 9.
fn with_cell(ret: &str, body: &str) -> String {
    format!(
        "fn f(let c: Cell[i64], let k: bool) -> {ret} {{
    let h: par Fn(let i64) -> i64 = fn [let c](let x: i64) -> i64 {{
        let y: i64 = std.sync.cell.get[i64](let c)
        ret y
    }}
    let g: par Fn(let i64) -> i64 = fn [](let x: i64) -> i64 {{
        ret x
    }}
{body}
}}
"
    )
}

const JOIN: &str = "    jp j(sink v: par Fn(let i64) -> i64) {
        let r: par Fn(let i64) -> i64 = move v
        let n: i64 = both(let r)
        ret n
    }
    if k {
        jump j(h)
    } else {
        jump j(g)
    }";

#[test]
fn through_a_join_point() {
    assert_eq!(codes(&with_cell("i64", JOIN)), at("E417", &[11]));
}

#[test]
fn through_a_var_store() {
    let body = "    var r: par Fn(let i64) -> i64 = copy g
    if k {
        r = move h
    }
    let n: i64 = both(let r)
    ret n";
    assert_eq!(codes(&with_cell("i64", body)), at("E417", &[13]));
}

#[test]
fn through_a_loop_back_edge() {
    let body = "    var r: par Fn(let i64) -> i64 = copy g
    var s: i64 = 0
    loop 'l {
        if k {
            break 'l
        }
        let n: i64 = both(let r)
        s = add_checked_i64(let s, let n)
        r = copy h
    }
    ret s";
    assert_eq!(codes(&with_cell("i64", body)), at("E417", &[15]));
}

#[test]
fn through_a_tuple_part_and_a_record_field() {
    let body = "    let t: Tuple(par Fn(let i64) -> i64, i64) = (h, 1)
    let p: par Fn(let i64) -> i64 = t._0
    let n: i64 = both(let p)
    let b: Box = Box { f: g }
    let w: Box = copy b
    let q: par Fn(let i64) -> i64 = w.f
    let m: i64 = both(let q)
    ret m";
    assert_eq!(codes(&with_cell("i64", body)), at("E417", &[11]));
    let body = "    let b: Box = Box { f: h }
    let q: par Fn(let i64) -> i64 = b.f
    let m: i64 = both(let q)
    ret m";
    assert_eq!(codes(&with_cell("i64", body)), at("E417", &[11]));
}

#[test]
fn through_a_closure_that_captures_it() {
    let body = "    jp j(sink v: par Fn(let i64) -> i64) {
        let r: par Fn(let i64) -> i64 = move v
        let w: par Fn(let i64) -> i64 = fn [let r](let x: i64) -> i64 {
            let y: i64 = r(let x)
            ret y
        }
        let n: i64 = both(let w)
        ret n
    }
    if k {
        jump j(h)
    } else {
        jump j(g)
    }";
    assert_eq!(codes(&with_cell("i64", body)), at("E417", &[15]));
}

#[test]
fn through_a_join_point_into_par_branches() {
    let body = "    jp j(sink v: par Fn(let i64) -> i64) {
        let r: par Fn(let i64) -> i64 = move v
        par {
            { let a: i64 = r(let 1) }
            { let b: i64 = r(let 2) }
        }
        let n: i64 = add_checked_i64(let a, let b)
        ret n
    }
    if k {
        jump j(h)
    } else {
        jump j(g)
    }";
    assert_eq!(codes(&with_cell("i64", body)), at("E417", &[13]));
}

#[test]
fn through_a_join_point_onto_a_channel() {
    let src =
        "fn f(inout tx: Sender[Fn() -> i64], let r: Rc[i64], let k: bool) -> Unit fail Cancelled {
    let h: Fn() -> i64 = fn [let r]() -> i64 {
        ret 0
    }
    let g: Fn() -> i64 = fn []() -> i64 {
        ret 0
    }
    jp j(sink v: Fn() -> i64) {
        let x: Fn() -> i64 = move v
        std.chan.sender.send[Fn() -> i64](inout tx, sink x)?
        ret ()
    }
    if k {
        jump j(h)
    } else {
        jump j(g)
    }
}
";
    assert_eq!(codes(src), at("E415", &[10]));
}

/// `fn f(...)` with the closure `h` capturing a `Mutex` (not Freeze) and `g`, then `JOIN`.
fn with_mutex(caps: &str) -> String {
    format!(
        "fn f({caps}let m: Mutex[i64], let k: bool) -> i64 {{
    let h: par Fn(let i64) -> i64 = fn [let m](let x: i64) -> i64 {{
        let d: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
        let y: i64 = std.sync.mutex.guard.get[i64](let d)
        ret y
    }}
    let g: par Fn(let i64) -> i64 = fn [](let x: i64) -> i64 {{
        ret x
    }}
{JOIN}
}}
"
    )
}

#[test]
fn freeze_through_a_join_point() {
    assert_eq!(codes(&with_mutex("")), at("E709", &[12]));
    assert_eq!(codes(&with_mutex("cap nondet: Nondet, ")), []);
}

#[test]
fn legal_programs_stay_accepted() {
    // A Sync closure through a join point to a `par` parameter.
    let src = "fn f(let k: bool) -> i64 {
    let h: par Fn(let i64) -> i64 = fn [](let x: i64) -> i64 {
        ret x
    }
    let g: par Fn(let i64) -> i64 = fn [](let x: i64) -> i64 {
        ret x
    }
"
    .to_owned()
        + JOIN
        + "\n}\n";
    assert_eq!(codes(&src), []);
    // A closure that is not Sync through a join point to a plain parameter.
    let body = "    jp j(sink v: par Fn(let i64) -> i64) {
        let r: par Fn(let i64) -> i64 = move v
        let n: i64 = one(let r)
        ret n
    }
    if k {
        jump j(h)
    } else {
        jump j(g)
    }";
    assert_eq!(codes(&with_cell("i64", body)), []);
}

/// `fn f(inout m: i64, let k: bool)` that binds `h`, a closure capturing `capture` (`n`, a `var`,
/// or the `inout` parameter `m`) by reference, and `g` capturing nothing, then runs `body`; its
/// first line is 10.
fn by_reference(capture: &str, body: &str) -> String {
    format!(
        "fn f(inout m: i64, let k: bool) -> i64 {{
    var n: i64 = 0
    let h: par Fn(let i64) -> i64 = fn [inout {capture}](let x: i64) -> i64 {{
        {capture} = add_checked_i64(let {capture}, let x)
        ret {capture}
    }}
    let g: par Fn(let i64) -> i64 = fn [](let x: i64) -> i64 {{
        ret x
    }}
{body}
}}
"
    )
}

#[test]
fn a_by_reference_capture_is_not_sync() {
    let body = "    let r: i64 = both(let h)
    ret r";
    for capture in ["n", "m"] {
        assert_eq!(codes(&by_reference(capture, body)), at("E417", &[10]));
    }
}

#[test]
fn a_by_reference_capture_through_a_copy_a_join_point_and_a_closure() {
    let body = "    let c: par Fn(let i64) -> i64 = move h
    let r: i64 = both(let c)
    ret r";
    assert_eq!(codes(&by_reference("n", body)), at("E417", &[11]));
    assert_eq!(codes(&by_reference("m", JOIN)), at("E417", &[12]));
    let body = "    let w: par Fn(let i64) -> i64 = fn [let h](let x: i64) -> i64 {
        let y: i64 = h(let x)
        ret y
    }
    let r: i64 = both(let w)
    ret r";
    assert_eq!(codes(&by_reference("n", body)), at("E417", &[14]));
}

#[test]
fn a_by_reference_capture_in_par_branches() {
    // Run by two branches (R436), and by one, checked by its type (R1066).
    let two = "    par {
        { let a: i64 = h(let 1) }
        { let b: i64 = h(let 2) }
    }
    let c: i64 = add_checked_i64(let a, let b)
    ret c";
    assert_eq!(codes(&by_reference("n", two)), at("E417", &[12]));
    let one = "    par {
        { let a: i64 = h(let 1) }
        { let b: i64 = copy n }
    }
    let c: i64 = add_checked_i64(let a, let b)
    ret c";
    assert_eq!(codes(&by_reference("n", one)), at("E417", &[11]));
}

#[test]
fn a_by_reference_capture_on_a_channel() {
    // Sending it escapes too (E406, 4.6); it is not Send either (E415).
    let src = "fn f(inout tx: Sender[Fn() -> i64], inout m: i64) -> Unit fail Cancelled {
    let h: Fn() -> i64 = fn [inout m]() -> i64 {
        ret m
    }
    std.chan.sender.send[Fn() -> i64](inout tx, sink h)?
    ret ()
}
";
    let found = codes(src);
    assert!(found.contains(&("E415".to_owned(), 5)), "{found:?}");
}

#[test]
fn legal_by_reference_and_by_value_captures_stay_accepted() {
    // A by-reference capture run by a plain callee and called where it is made.
    let body = "    let r: i64 = one(let h)
    let s: i64 = h(let 2)
    let t: i64 = add_checked_i64(let r, let s)
    ret t";
    for capture in ["n", "m"] {
        assert_eq!(codes(&by_reference(capture, body)), []);
    }
    // A by-value capture of a `var` passed to a `par` parameter.
    let src = "fn f() -> i64 {
    var n: i64 = 0
    n = add_checked_i64(let n, let 1)
    let h: par Fn(let i64) -> i64 = fn [let n](let x: i64) -> i64 {
        let y: i64 = add_checked_i64(let n, let x)
        ret y
    }
    let r: i64 = both(let h)
    ret r
}
";
    assert_eq!(codes(src), []);
}
