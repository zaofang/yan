//! A read through a view reads the places it lends (#4369): a view a std call returns holds
//! none of the closures of what it lends (R1551), so an element, a field, a slice, an iterator or
//! an argument read through it, or through a view of it, takes what those places hold: the auto
//! traits the closures lack (R1292), the capabilities they capture (R1525, R1526) and their
//! failure (R1536), as a read of the list itself does. A view that later lends more, as a join
//! point's parameter does, gives the reads checked before it that too.

use crate::check;

const PRELUDE: &str = "record Bad { code: i64 }
record Hold { v: View[par Fn(let i64) -> i64], n: i64 }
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
fn run(let f: Fn(let Str) -> Unit) -> Unit {
    let u: Unit = f(let \"x\")
    ret u
}
fn count(cap io: Io, let v: View[Fn(let Str) -> Unit]) -> i64 {
    ret 0
}
fn check_v(let v: i64) -> i64 fail Bad {
    ret v
}
fn put_i(let m: MutView[Fn(let i64) -> i64], let f: Fn(let i64) -> i64) -> Unit {
    m[0] = copy f
    ret ()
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

/// `fn f(let c: Cell[i64])` that puts the closure `h`, bound at `ty` and capturing `c` (not
/// Sync), in the list `xs`, then runs `body`; its first line is 8.
fn in_list(ty: &str, body: &str) -> String {
    format!(
        "fn f(let c: Cell[i64]) -> i64 {{
    let h: {ty} = fn [let c](let x: i64) -> i64 {{
        let y: i64 = std.sync.cell.get[i64](let c)
        ret y
    }}
    var xs: List[{ty}] = std.list.new[{ty}]()
    std.list.append[{ty}](inout xs, sink h)
{body}
}}
"
    )
}

const PAR: &str = "par Fn(let i64) -> i64";
const VIEW: &str =
    "    let v: View[par Fn(let i64) -> i64] = std.list.view[par Fn(let i64) -> i64](let xs)\n";

#[test]
fn an_element_read_through_a_view_keeps_what_its_closure_lacks() {
    let body = format!(
        "{VIEW}    let e: par Fn(let i64) -> i64 = v[0]
    let n: i64 = both(let e)
    ret n"
    );
    assert_eq!(codes(&in_list(PAR, &body)), at("E417", &[10]));
}

#[test]
fn a_slice_of_a_view_reads_the_list() {
    let body = format!(
        "{VIEW}    let s: View[par Fn(let i64) -> i64] = std.slices.slice_exact[par Fn(let i64) -> i64](let v, let 0, let 1)
    let e: par Fn(let i64) -> i64 = s[0]
    let n: i64 = both(let e)
    ret n"
    );
    assert_eq!(codes(&in_list(PAR, &body)), at("E417", &[11]));
}

#[test]
fn an_iterator_over_a_view_reads_the_list() {
    let body = format!(
        "{VIEW}    let i: Iter[par Fn(let i64) -> i64] = std.slices.iter[par Fn(let i64) -> i64](let v)
    let e: par Fn(let i64) -> i64 = std.iter.ops.current[par Fn(let i64) -> i64](let i)
    let n: i64 = both(let e)
    ret n"
    );
    assert_eq!(codes(&in_list(PAR, &body)), at("E417", &[11]));
}

#[test]
fn a_mut_view_made_after_the_write_reads_the_list() {
    let body = "    let m: MutView[par Fn(let i64) -> i64] = std.list.mut_view[par Fn(let i64) -> i64](inout xs)
    let e: par Fn(let i64) -> i64 = m[0]
    let n: i64 = both(let e)
    ret n";
    assert_eq!(codes(&in_list(PAR, body)), at("E417", &[10]));
}

#[test]
fn a_view_held_by_a_record_reads_the_list() {
    let body = format!(
        "{VIEW}    let r: Hold = Hold {{ v: v, n: 1 }}
    let e: par Fn(let i64) -> i64 = r.v[0]
    let n: i64 = both(let e)
    ret n"
    );
    assert_eq!(codes(&in_list(PAR, &body)), at("E417", &[11]));
}

#[test]
fn a_join_point_reads_the_view_it_is_given_later() {
    // The body is checked before the jump that gives `p` its view (R764).
    let body = format!(
        "    jp j(sink p: View[par Fn(let i64) -> i64]) {{
        let w: View[par Fn(let i64) -> i64] = p
        let e: par Fn(let i64) -> i64 = w[0]
        let n: i64 = both(let e)
        ret n
    }}
{VIEW}    jump j(v)"
    );
    assert_eq!(codes(&in_list(PAR, &body)), at("E417", &[11]));
}

#[test]
fn a_closure_read_through_a_view_keeps_its_capabilities() {
    let src = "fn f(cap io: Io) -> Unit {
    let z: Fn(let Str) -> Unit = fn [](let s: Str) -> Unit {
        ret ()
    }
    var xs: List[Fn(let Str) -> Unit] = std.list.new[Fn(let Str) -> Unit]()
    std.list.append[Fn(let Str) -> Unit](inout xs, sink z)
    let g: Fn(let Str) -> Unit = fn [let io](let s: Str) -> Unit {
        let u: Unit = std.io.print(cap io, let s)
        ret u
    }
    let m: MutView[Fn(let Str) -> Unit] = std.list.mut_view[Fn(let Str) -> Unit](inout xs)
    m[0] = copy g
    let v: View[Fn(let Str) -> Unit] = std.list.view[Fn(let Str) -> Unit](let xs)
    let k: i64 = count(cap io, let v)
    let e: Fn(let Str) -> Unit = v[0]
    let u: Unit = run(let e)
    let w: Unit = e(let \"y\")
    ret w
}
";
    // Passing the view itself lends the list and lets out none of its closures (R1551); it has
    // their capabilities, which `count` declares (#4376).
    assert_eq!(codes(src), at("E301", &[16]));
}

/// `fn f` that puts a fail-transparent closure in its list `xs` through `put_i`, then runs `body`
/// with the view `w` of the list in scope; its first line is 13.
fn failing(params: &str, body: &str) -> String {
    format!(
        "fn f({params}) -> Unit fail Bad {{
    let z: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {{
        ret v
    }}
    var xs: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    std.list.append[Fn(let i64) -> i64](inout xs, sink z)
    let g: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {{
        let y: i64 = check_v(let v)?
        ret y
    }}
    let m: MutView[Fn(let i64) -> i64] = std.list.mut_view[Fn(let i64) -> i64](inout xs)
    put_i(let m, let g)
{body}
}}
"
    )
}

#[test]
fn a_closure_read_through_a_view_carries_its_failure() {
    let body = "    let w: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let xs)
    let e: Fn(let i64) -> i64 = copy w[0]
    let r: i64 = e(let 1)?
    std.list.append[Fn(let i64) -> i64](inout out, sink e)
    ret ()";
    let src = failing("inout out: List[Fn(let i64) -> i64]", body);
    // The borrow of `xs` stored in `out` is E414 too.
    let got = codes(&src);
    assert!(got.contains(&("E426".to_owned(), 16)), "{got:?}");
}

#[test]
fn a_join_point_carries_the_failure_of_the_view_it_is_given_later() {
    let body = "    jp j(sink p: View[Fn(let i64) -> i64]) {
        let e: Fn(let i64) -> i64 = copy p[0]
        std.list.append[Fn(let i64) -> i64](inout out, sink e)
        ret ()
    }
    let w: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let xs)
    jump j(w)";
    let src = failing("inout out: List[Fn(let i64) -> i64]", body);
    let got = codes(&src);
    assert!(got.contains(&("E426".to_owned(), 15)), "{got:?}");
}

#[test]
fn a_plain_closure_read_through_a_view_passes_to_a_plain_parameter() {
    let ty = "Fn(let i64) -> i64";
    let body = "    let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let xs)
    let e: Fn(let i64) -> i64 = v[0]
    let n: i64 = one(let e)
    ret n";
    assert_eq!(codes(&in_list(ty, body)), []);
}

#[test]
fn a_sync_closure_read_through_a_view_passes_to_par() {
    let src = format!(
        "fn f() -> i64 {{
    let h: par Fn(let i64) -> i64 = fn [](let x: i64) -> i64 {{
        ret x
    }}
    var xs: List[par Fn(let i64) -> i64] = std.list.new[par Fn(let i64) -> i64]()
    std.list.append[par Fn(let i64) -> i64](inout xs, sink h)
{VIEW}    let e: par Fn(let i64) -> i64 = v[0]
    let n: i64 = both(let e)
    ret n
}}
"
    );
    assert_eq!(codes(&src), []);
}

#[test]
fn a_failing_closure_read_through_a_view_is_called_where_it_is_read() {
    let body = "    let w: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let xs)
    let e: Fn(let i64) -> i64 = w[0]
    let r: i64 = e(let 1)?
    ret ()";
    assert_eq!(codes(&failing("", body)), []);
}
