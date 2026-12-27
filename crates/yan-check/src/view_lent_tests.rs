//! A view has the auto traits and capabilities of the places it lends (#4376): a reference has
//! its referent's auto traits and capture set, so a `par` branch that borrows a view of a closure
//! that is not Sync needs it Sync by its type (E417, R1066), and a callee given a view of a closure
//! that captures `io` runs it, so it declares `io` (E301, R1025). The view still holds none of the
//! captures that keep its places' closures from escaping, and a view whose type cannot hold a
//! closure has none of them (R1550).

use crate::check;

const PRELUDE: &str = "record Rec { fs: List[Fn(let i64) -> i64], ns: List[i64] }
fn run(let v: View[Fn(let Str) -> Unit]) -> Unit {
    let f: Fn(let Str) -> Unit = v[0]
    let u: Unit = f(let \"x\")
    ret u
}
fn run_io(cap io: Io, let v: View[Fn(let Str) -> Unit]) -> Unit {
    let f: Fn(let Str) -> Unit = v[0]
    let u: Unit = f(let \"x\")
    ret u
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

/// `fn f(let c: Cell[i64])` that puts `h`, a closure capturing `c` (not Sync), or one capturing
/// nothing when `plain`, in the list `xs`, takes the view `v` of it and runs `body`; its first
/// line is 9.
fn in_view(plain: bool, body: &str) -> String {
    let caps = if plain { "" } else { "let c" };
    let get = if plain {
        "let y: i64 = x"
    } else {
        "let y: i64 = std.sync.cell.get[i64](let c)"
    };
    format!(
        "fn f(let c: Cell[i64]) -> i64 {{
    let h: Fn(let i64) -> i64 = fn [{caps}](let x: i64) -> i64 {{
        {get}
        ret y
    }}
    var xs: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    std.list.append[Fn(let i64) -> i64](inout xs, sink h)
    let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let xs)
{body}
}}
"
    )
}

const TWO: &str = "    par {
        {
            let e: Fn(let i64) -> i64 = v[0]
            let a: i64 = e(let 1)
        }
        {
            let g: Fn(let i64) -> i64 = v[0]
            let b: i64 = g(let 2)
        }
    }
    let n: i64 = add_checked_i64(let a, let b)
    ret n";

#[test]
fn two_branches_that_borrow_a_view_of_a_closure_that_is_not_sync() {
    assert_eq!(codes(&in_view(false, TWO)), at("E417", &[15]));
}

#[test]
fn one_branch_that_borrows_a_view_of_a_closure_that_is_not_sync() {
    let body = "    par {
        {
            let e: Fn(let i64) -> i64 = v[0]
            let a: i64 = e(let 1)
        }
        {
            let b: i64 = 2
        }
    }
    let n: i64 = add_checked_i64(let a, let b)
    ret n";
    assert_eq!(codes(&in_view(false, body)), at("E417", &[11]));
}

#[test]
fn branches_that_borrow_a_view_of_a_closure_that_captures_nothing() {
    assert_eq!(codes(&in_view(true, TWO)), []);
}

#[test]
fn a_view_written_later_is_checked_in_a_branch_checked_before() {
    // The join point's body is checked before the jump that gives `p` its view (R764).
    let src = "fn f(let c: Cell[i64]) -> i64 {
    let h: Fn(let i64) -> i64 = fn [let c](let x: i64) -> i64 {
        let y: i64 = std.sync.cell.get[i64](let c)
        ret y
    }
    var xs: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    std.list.append[Fn(let i64) -> i64](inout xs, sink h)
    jp j(sink p: View[Fn(let i64) -> i64]) {
        par {
            {
                let e: Fn(let i64) -> i64 = p[0]
                let a: i64 = e(let 1)
            }
            {
                let b: i64 = 2
            }
        }
        let n: i64 = add_checked_i64(let a, let b)
        ret n
    }
    let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let xs)
    jump j(v)
}
";
    assert_eq!(codes(src), at("E417", &[11]));
}

/// `fn f(cap io: Io)` that puts a closure capturing `io` in the list `xs` through a `MutView`
/// and runs `body`; its first line is 13.
fn with_io(body: &str) -> String {
    format!(
        "fn f(cap io: Io) -> Unit {{
    let z: Fn(let Str) -> Unit = fn [](let s: Str) -> Unit {{
        ret ()
    }}
    var xs: List[Fn(let Str) -> Unit] = std.list.new[Fn(let Str) -> Unit]()
    std.list.append[Fn(let Str) -> Unit](inout xs, sink z)
    let g: Fn(let Str) -> Unit = fn [let io](let s: Str) -> Unit {{
        let u: Unit = std.io.print(cap io, let s)
        ret u
    }}
    let m: MutView[Fn(let Str) -> Unit] = std.list.mut_view[Fn(let Str) -> Unit](inout xs)
    m[0] = copy g
{body}
}}
"
    )
}

#[test]
fn a_callee_given_a_view_of_a_closure_that_captures_io_declares_it() {
    let body = "    let v: View[Fn(let Str) -> Unit] = std.list.view[Fn(let Str) -> Unit](let xs)
    let u: Unit = run(let v)
    let w: Unit = run_io(cap io, let v)
    ret w";
    assert_eq!(codes(&with_io(body)), at("E301", &[14]));
}

#[test]
fn a_view_of_a_view_has_the_capabilities_of_the_list() {
    let body = "    let v: View[Fn(let Str) -> Unit] = std.list.view[Fn(let Str) -> Unit](let xs)
    let s: View[Fn(let Str) -> Unit] = std.slices.slice_exact[Fn(let Str) -> Unit](let v, let 0, let 1)
    let u: Unit = run(let s)
    ret u";
    assert_eq!(codes(&with_io(body)), at("E301", &[15]));
}

#[test]
fn a_view_of_numbers_has_none_of_the_closures_beside_them() {
    // `r` holds a closure that is not Sync; the view of its numbers holds none (R1550).
    let body = "    let ns: List[i64] = std.list.new[i64]()
    var r: Rec = Rec { fs: xs, ns: ns }
    let w: MutView[i64] = std.list.mut_view[i64](inout r.ns)
    par {
        {
            let a: i64 = w[0]
        }
        {
            let b: i64 = 2
        }
    }
    let n: i64 = add_checked_i64(let a, let b)
    ret n";
    let src = in_view(false, body).replace(
        "    let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let xs)\n",
        "",
    );
    assert_eq!(codes(&src), []);
}
