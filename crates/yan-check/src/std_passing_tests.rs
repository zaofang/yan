//! A std container holds what is put into it and gives it back on a read (#4363): a std callee
//! passes on what its arguments hold by its own declaration (`passing`), so a closure in a list,
//! a dict or an `Option` keeps the auto traits it lacks (R1292), the capabilities it captures
//! (R1525) and its failure (R1536), and a value whose type cannot hold a closure holds none
//! (R1550).

use crate::check;

const PRELUDE: &str = "record Bad { code: i64 }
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
fn check_v(let v: i64) -> i64 fail Bad {
    ret v
}
fn put(cap io: Io, let m: MutView[Fn(let Str) -> Unit], let f: Fn(let Str) -> Unit) -> Unit {
    m[0] = copy f
    ret ()
}
fn put_i(let m: MutView[Fn(let i64) -> i64], let f: Fn(let i64) -> i64) -> Unit {
    m[0] = copy f
    ret ()
}
fn count(cap io: Io, let m: MutView[Fn(let Str) -> Unit]) -> i64 {
    ret 0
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

/// `fn f(let c: Cell[i64])` that binds the closure `h` at `ty` capturing `c` (not Sync) and
/// puts it in the list `xs`, then runs `body`; its first line is 8.
fn in_list(ty: &str, ret: &str, body: &str) -> String {
    format!(
        "fn f(let c: Cell[i64]) -> {ret} {{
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

#[test]
fn an_element_read_by_index_keeps_what_its_closure_lacks() {
    let body = "    let e: par Fn(let i64) -> i64 = xs[0]
    let n: i64 = both(let e)
    ret n";
    assert_eq!(codes(&in_list(PAR, "i64", body)), at("E417", &[9]));
}

#[test]
fn an_element_read_by_get_keeps_what_its_closure_lacks() {
    let body = "    let o: Option[par Fn(let i64) -> i64] = std.list.get[par Fn(let i64) -> i64](let xs, let 0)
    match o {
        Some { value: e } => {
            let n: i64 = both(let e)
            ret n
        }
        None => {
            ret 0
        }
    }";
    assert_eq!(codes(&in_list(PAR, "i64", body)), at("E417", &[11]));
}

#[test]
fn a_popped_element_keeps_what_its_closure_lacks() {
    let body = "    let e: par Fn(let i64) -> i64 = std.list.pop[par Fn(let i64) -> i64](inout xs)
    let n: i64 = both(let e)
    ret n";
    assert_eq!(codes(&in_list(PAR, "i64", body)), at("E417", &[9]));
}

#[test]
fn a_dict_value_keeps_what_its_closure_lacks() {
    let src = "fn f(let c: Cell[i64]) -> i64 {
    let h: par Fn(let i64) -> i64 = fn [let c](let x: i64) -> i64 {
        let y: i64 = std.sync.cell.get[i64](let c)
        ret y
    }
    var d: Map[Str, par Fn(let i64) -> i64] = std.dict.new[Str, par Fn(let i64) -> i64]()
    std.dict.insert[Str, par Fn(let i64) -> i64](inout d, sink \"a\", sink h)
    let e: par Fn(let i64) -> i64 = std.dict.index[Str, par Fn(let i64) -> i64](let d, let \"a\")
    let n: i64 = both(let e)
    ret n
}
";
    assert_eq!(codes(src), at("E417", &[9]));
}

#[test]
fn a_plain_closure_in_a_list_passes_to_a_plain_parameter() {
    let ty = "Fn(let i64) -> i64";
    let body = "    let e: Fn(let i64) -> i64 = xs[0]
    let n: i64 = one(let e)
    ret n";
    assert_eq!(codes(&in_list(ty, "i64", body)), []);
}

#[test]
fn a_sync_closure_in_a_list_passes_to_par() {
    let src = "fn f() -> i64 {
    let h: par Fn(let i64) -> i64 = fn [](let x: i64) -> i64 {
        ret x
    }
    var xs: List[par Fn(let i64) -> i64] = std.list.new[par Fn(let i64) -> i64]()
    std.list.append[par Fn(let i64) -> i64](inout xs, sink h)
    let e: par Fn(let i64) -> i64 = xs[0]
    let n: i64 = both(let e)
    ret n
}
";
    assert_eq!(codes(src), []);
}

/// `fn f` whose list `xs` gets, through the user function `put`, a closure capturing `io`, then
/// runs `body`; its first line is 13.
fn with_io(ret: &str, body: &str) -> String {
    format!(
        "fn f(cap io: Io) -> {ret} {{
    let z: Fn(let Str) -> Unit = fn [](let s: Str) -> Unit {{
        ret ()
    }}
    var xs: List[Fn(let Str) -> Unit] = std.list.new[Fn(let Str) -> Unit]()
    std.list.append[Fn(let Str) -> Unit](inout xs, sink z)
    let h: Fn(let Str) -> Unit = fn [let io](let s: Str) -> Unit {{
        let u: Unit = std.io.print(cap io, let s)
        ret u
    }}
    let m: MutView[Fn(let Str) -> Unit] = std.list.mut_view[Fn(let Str) -> Unit](inout xs)
    put(cap io, let m, let h)
{body}
}}
"
    )
}

#[test]
fn a_read_of_a_list_holds_the_capabilities_of_its_closures() {
    let body =
        "    let o: Option[Fn(let Str) -> Unit] = std.list.get[Fn(let Str) -> Unit](let xs, let 0)
    ret o";
    assert_eq!(
        codes(&with_io("Option[Fn(let Str) -> Unit]", body)),
        at("E306", &[7])
    );
}

#[test]
fn a_view_of_a_list_holds_none_of_its_closures() {
    // The view lends the list (RFC 0221); what the list holds stays with it, and the view has the
    // capabilities of its closures, which `count` declares (#4376).
    let body =
        "    let v: MutView[Fn(let Str) -> Unit] = std.list.mut_view[Fn(let Str) -> Unit](inout xs)
    let n: i64 = count(cap io, let v)
    ret n";
    assert_eq!(codes(&with_io("i64", body)), []);
}

#[test]
fn a_read_of_a_list_carries_the_failure_of_its_closures() {
    let src = "fn f() -> Option[Fn(let i64) -> i64] fail Bad {
    let z: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {
        ret v
    }
    var xs: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    std.list.append[Fn(let i64) -> i64](inout xs, sink z)
    let h: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {
        let w: i64 = check_v(let v)?
        ret w
    }
    let m: MutView[Fn(let i64) -> i64] = std.list.mut_view[Fn(let i64) -> i64](inout xs)
    put_i(let m, let h)
    let o: Option[Fn(let i64) -> i64] = std.list.get[Fn(let i64) -> i64](let xs, let 0)
    ret o
}
";
    assert_eq!(codes(src), at("E426", &[14]));
}

#[test]
fn a_value_whose_type_cannot_hold_a_closure_carries_no_failure() {
    let src = "fn f(let xs: List[i64]) -> List[i64] fail Bad {
    let g: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {
        let w: i64 = check_v(let v)?
        ret w
    }
    let i: Iter[i64] = std.list.iter[i64](let xs)
    let j: Iter[i64] = std.iter.ops.map[i64, i64](sink i, let g)
    let ys: List[i64] = std.iter.ops.collect[i64](let j)
    ret ys
}
";
    assert_eq!(codes(src), []);
}

#[test]
fn a_send_checks_the_value_sent_not_the_sender() {
    let src = "fn f(inout tx: Sender[Fn() -> i64], let r: Rc[i64]) -> Unit fail Cancelled {
    let g: Fn() -> i64 = fn [let r]() -> i64 {
        ret 1
    }
    std.chan.sender.send[Fn() -> i64](inout tx, sink g)?
    ret ()
}
";
    assert_eq!(codes(src), at("E415", &[5]));
}
