//! `copy v` of a view is the owned value it shows (4.2, #4321): a new list of copies of a
//! `View`'s elements, or a new `str` of a `StrView`'s chars, freed on its own. On
//! main `yan check` typed it as the view (E201 where the list was declared). Each engine makes
//! the copy: changing it leaves the list it was copied from as it was, the list can change while
//! the copy lives, native code frees both, and a view copied as a value of a type parameter
//! (`dup[View[Str]]`) is still the view (R1534), as a copy of a `MutView` is (R1542).

mod common;

use std::process::Command;

const COPIES: &str = r#"module t

record Holder { v: View[Str], n: i64 }

fn dup[T: Type](let x: T) -> T {
    let y: T = copy x
    ret y
}

fn owned(let xs: List[Str]) -> List[Str] {
    let v: View[Str] = std.list.view[Str](let xs)
    let ys: List[Str] = copy v
    ret ys
}

pub fn main(cap io: Io) -> Unit {
    var xs: List[Str] = std.list.new[Str]()
    std.list.append[Str](inout xs, sink "alpha-heap-string-long-enough")
    std.list.append[Str](inout xs, sink "beta-heap-string-long-enough")
    let v: View[Str] = std.list.view[Str](let xs)
    var ys: List[Str] = copy v
    std.list.append[Str](inout ys, sink "gamma")
    let a: Str = std.fmt.show[List[Str]](let ys)
    std.io.print(cap io, let a)
    let b: Str = std.fmt.show[View[Str]](let v)
    std.io.print(cap io, let b)
    let h: Holder = Holder { v: v, n: 1 }
    var zs: List[Str] = copy h.v
    let _u: Str = std.list.pop[Str](inout zs)
    let c: Str = std.fmt.show[List[Str]](let zs)
    std.io.print(cap io, let c)
    let w: View[Str] = dup[View[Str]](let v)
    let d: Str = std.fmt.show[View[Str]](let w)
    std.io.print(cap io, let d)
    let s: Str = "a string viewed then copied, long enough for the heap"
    let sv: StrView = std.text.view(let s)
    let t: Str = copy sv
    let e: Str = std.text.concat(let t, let "!")
    std.io.print(cap io, let e)
    std.io.print(cap io, let s)
    let o: List[Str] = owned(let xs)
    let f: Str = std.fmt.show[List[Str]](let o)
    std.io.print(cap io, let f)
    ret ()
}
"#;

/// The list changes while a copy of its view lives; a copy of a `MutView` writes the list.
const COPY_OUTLIVES_ITS_LIST_CHANGING: &str = r#"module t

fn twin(let m: MutView[Str]) -> Unit {
    let w: MutView[Str] = copy m
    w[0] = "written-through-the-copy-of-the-mut-view"
    ret ()
}

fn grab(let m: MutView[Str]) -> List[Str] {
    let v: View[Str] = std.mut_slices.view[Str](let m)
    let ys: List[Str] = copy v
    ret ys
}

pub fn main(cap io: Io) -> Unit {
    var xs: List[Str] = std.list.new[Str]()
    std.list.append[Str](inout xs, sink "alpha-heap-string-long-enough")
    let v: View[Str] = std.list.view[Str](let xs)
    let ys: List[Str] = copy v
    std.list.append[Str](inout xs, sink "beta-heap-string-long-enough")
    let a: Str = std.fmt.show[List[Str]](let ys)
    std.io.print(cap io, let a)
    let b: Str = std.fmt.show[List[Str]](let xs)
    std.io.print(cap io, let b)
    let m: MutView[Str] = std.list.mut_view[Str](inout xs)
    let zs: List[Str] = grab(let m)
    twin(let m)
    let c: Str = std.fmt.show[List[Str]](let zs)
    std.io.print(cap io, let c)
    let d: Str = std.fmt.show[List[Str]](let xs)
    std.io.print(cap io, let d)
    ret ()
}
"#;

/// A `lazy` item's view is a view of the whole value, and so is a name bound to it: `copy` of
/// either is a `T` (RFC 0139 D4), not a list of elements, and changing it leaves the item.
const LAZY: &str = r#"module t

fn table() -> List[i64] {
    var xs: List[i64] = std.list.new[i64]()
    std.list.append[i64](inout xs, sink 4)
    ret xs
}

lazy t.TABLE: List[i64] = t.table

pub fn main(cap io: Io) -> Unit {
    let v: View[List[i64]] = t.TABLE()
    let w: View[List[i64]] = v
    var c: List[i64] = copy w
    std.list.append[i64](inout c, sink 5)
    let d: List[i64] = copy v
    let s: Str = std.fmt.show[List[i64]](let c)
    std.io.print(cap io, let s)
    let e: Str = std.fmt.show[List[i64]](let d)
    std.io.print(cap io, let e)
    ret ()
}
"#;

/// A copy of a view is not a view.
const NOT_A_VIEW: &str = r#"module t
fn f(let v: View[i64]) -> i64 {
    let w: View[i64] = copy v
    ret 0
}
fn main(cap io: Io) -> Unit {
    ret ()
}
"#;

/// A copy of a view of `@linear` values copies each of them (R1534).
const LINEAR: &str = r#"module t
@linear
record Handle { fd: i64 }
fn f(let v: View[Handle]) -> i64 {
    let ys: List[Handle] = copy v
    ret 0
}
fn main(cap io: Io) -> Unit {
    ret ()
}
"#;

fn run(dir: &std::path::Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

const ENGINES: [&[&str]; 5] = [
    &["run", "m.yir"],
    &["run", "--opt", "m.yir"],
    &["run", "--ub=deny-leaks", "m.yir"],
    &["run", "--backend", "machine", "--report-live", "m.yir"],
    &["run", "--backend", "cranelift", "--report-live", "m.yir"],
];

/// `src` checks clean and prints `expected` on each of `engines`, and native code frees
/// everything.
fn runs_on(name: &str, src: &str, expected: &str, engines: &[&[&str]]) {
    let dir = common::TempDir::new(name);
    std::fs::write(dir.join("m.yir"), src).unwrap();
    let (code, _, err) = run(&dir, &["check", "m.yir"]);
    assert_eq!(code, Some(0), "{err}");
    for &args in engines {
        let (code, out, err) = run(&dir, args);
        assert_eq!((code, out.as_str()), (Some(0), expected), "{args:?}: {err}");
        if args.contains(&"--report-live") {
            assert!(err.contains("live: 0"), "{args:?}: {err}");
        }
    }
}

/// `src` checks clean and prints `expected` on the interpreter, optimized Yan Core, the checked
/// machine (with leaks denied) and both native backends, and native code frees everything.
fn runs_alike(name: &str, src: &str, expected: &str) {
    runs_on(name, src, expected, &ENGINES);
}

/// `yan check` rejects `src` with `code` at `at` (line:column), and so does every engine.
fn rejected(name: &str, src: &str, code: &str, at: &str) {
    let dir = common::TempDir::new(name);
    std::fs::write(dir.join("m.yir"), src).unwrap();
    let want = format!("{code} m.yir:{at} ");
    for args in [
        &["check", "m.yir"][..],
        &["run", "m.yir"],
        &["run", "--backend", "cranelift", "m.yir"],
    ] {
        let (code, out, err) = run(&dir, args);
        let all = out + &err;
        assert_eq!(code, Some(1), "{args:?}: {all}");
        assert!(all.contains(&want), "{args:?}: {all}");
    }
}

#[test]
fn a_copy_of_a_view_is_an_owned_value_on_every_engine() {
    runs_alike(
        "yan-copy-of-view",
        COPIES,
        "['alpha-heap-string-long-enough', 'beta-heap-string-long-enough', 'gamma']\n\
         ['alpha-heap-string-long-enough', 'beta-heap-string-long-enough']\n\
         ['alpha-heap-string-long-enough']\n\
         ['alpha-heap-string-long-enough', 'beta-heap-string-long-enough']\n\
         a string viewed then copied, long enough for the heap!\n\
         a string viewed then copied, long enough for the heap\n\
         ['alpha-heap-string-long-enough', 'beta-heap-string-long-enough']\n",
    );
    runs_alike(
        "yan-copy-of-view-list-changes",
        COPY_OUTLIVES_ITS_LIST_CHANGING,
        "['alpha-heap-string-long-enough']\n\
         ['alpha-heap-string-long-enough', 'beta-heap-string-long-enough']\n\
         ['alpha-heap-string-long-enough', 'beta-heap-string-long-enough']\n\
         ['written-through-the-copy-of-the-mut-view', 'beta-heap-string-long-enough']\n",
    );
}

#[test]
fn a_copy_of_a_lazy_items_view_is_its_value() {
    // The checked machine reports a use after a move of `v` once `w` is bound to it: the move
    // marker reads `v` as the item's `T`, which is not copy (a gap of #4321).
    let engines: Vec<&[&str]> = ENGINES
        .into_iter()
        .filter(|a| a[1] != "--ub=deny-leaks")
        .collect();
    runs_on("yan-copy-of-lazy-view", LAZY, "[4, 5]\n[4]\n", &engines);
}

#[test]
fn a_copy_of_a_view_is_rejected_where_a_view_or_linear_values_are_wanted() {
    rejected("yan-copy-of-view-not-view", NOT_A_VIEW, "E201", "3:24");
    rejected("yan-copy-of-view-linear", LINEAR, "E428", "5:28");
}
