//! What a join point's body binds, in Yan Core (#3406, #3145). The body is a block: its names
//! are out of scope before the jump, after it and after the block (E200), and an outer binding
//! of the name is in scope again. A `par` branch's join point bodies that it runs on every path
//! bind for the branch, and what they bind that nothing else in the `par` binds is visible after
//! it (9.2), its loans with it. On main the checker accepted reads of such names on paths that
//! never ran the body, and the engines disagreed: the interpreter printed 3 where native code
//! printed 5, compared a `Str` as an `i64`, reached `unreachable` or printed a register never
//! written. Each program here is rejected by `yan check`, or prints the same on every engine.

mod common;

use std::process::Command;

/// A branch's binding read after the `par`, where the branch rebinds the name after the join
/// point: the branch's own `let` is what the `par` exports.
const OWN_LET_WINS: &str = r#"module t
fn main(cap io: Io) -> Unit {
    par {
        { jp k() { let p: i64 = 5 }
          let p: i64 = 3
          jump k() }
    }
    let s: Str = std.fmt.show[i64](let p)
    std.io.print(cap io, let s)
    ret ()
}
"#;

/// The same with a join point body binding of another type: the export has one type.
const OWN_LET_TYPE: &str = r#"module t
fn main(cap io: Io) -> Unit {
    par {
        { jp k() { let p: Str = "five" }
          let p: i64 = 3
          jump k() }
    }
    let c: bool = eq_i64(let p, let 3)
    assert c
    let s: Str = std.fmt.show[i64](let p)
    std.io.print(cap io, let s)
    ret ()
}
"#;

/// Join point bodies outside a `par` rebind an outer name for the body only.
const BODY_SCOPED: &str = r#"module t
fn main(cap io: Io) -> Unit {
    let p: i64 = 3
    let c: bool = lt_i64(let 1, let 2)
    if c {
        jp a() { let p: i64 = 5 }
        jp b() { let p: i64 = 7 }
        if c { jump a() } else { jump b() }
    } else { }
    let s: Str = std.fmt.show[i64](let p)
    std.io.print(cap io, let s)
    ret ()
}
"#;

/// A branch whose only statement jumps to its join point exports what the body binds, also
/// over an outer binding of the name.
const EXPORTED: &str = r#"module t
fn main(cap io: Io) -> Unit {
    let q: i64 = 3
    par {
        { jp k() { let p: i64 = 5 }
          jump k() }
        { jp m() { let q: i64 = 6 }
          jump m() }
    }
    let s: Str = std.fmt.show[i64](let p)
    std.io.print(cap io, let s)
    let t: Str = std.fmt.show[i64](let q)
    std.io.print(cap io, let t)
    ret ()
}
"#;

/// Heap values bound by join point bodies of a plain and a concurrent `par`, read after it.
const HEAP: &str = r#"module t
fn main(cap io: Io) -> Unit {
    let c: bool = lt_i64(let 1, let 2)
    let h: Str = "hel"
    par concurrent {
        { jp k(sink v: Str) { let s: Str = move v }
          if c { let a: Str = std.text.concat(let h, let "lo-heap-string-long-enough")
                 jump k(a) } else { jump k("short") } }
        { jp m(sink v: Str) { let t: Str = move v }
          let b: Str = std.text.concat(let h, let "-other-heap-string-long")
          jump m(b) }
    }
    par {
        { jp n(sink v: Str) { let u: Str = move v }
          jump n(s) }
    }
    std.io.print(cap io, let u)
    std.io.print(cap io, let t)
    ret ()
}
"#;

/// A body the branch may skip binds for the body alone, and is dropped there.
const SKIPPED: &str = r#"module t
fn main(cap io: Io) -> Unit {
    let c: bool = lt_i64(let 1, let 2)
    let h: Str = "hel"
    par {
        { jp k() { let s: Str = std.text.concat(let h, let "lo-heap-string-long-enough") }
          if c { jump k() } else { } }
    }
    std.io.print(cap io, let h)
    ret ()
}
"#;

/// An exported view keeps its source borrowed after the `par`, and ends at its last read.
const VIEW: &str = r#"module t
fn show(cap io: Io, let v: StrView) -> Unit {
    let o: Str = std.text.of_view(let v)
    std.io.print(cap io, let o)
    ret ()
}
fn main(cap io: Io) -> Unit {
    let h: Str = "hel"
    var y: Str = std.text.concat(let h, let "lo-heap-string-long-enough")
    par {
        { jp k() { let v: StrView = std.text.view(let y) }
          jump k() }
    }
    show(cap io, let v)
    y = std.text.concat(let h, let "XXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXX")
    std.io.print(cap io, let y)
    ret ()
}
"#;

/// The program of #3145: the exported view's source is written while the view is read later.
const VIEW_WRITTEN: &str = r#"module t
fn show(cap io: Io, let v: StrView) -> Unit {
    let o: Str = std.text.of_view(let v)
    std.io.print(cap io, let o)
    ret ()
}
fn main(cap io: Io) -> Unit {
    let h: Str = "hel"
    var y: Str = std.text.concat(let h, let "lo-heap-string-long-enough")
    par {
        { jp k() { let v: StrView = std.text.view(let y) }
          jump k() }
    }
    y = std.text.concat(let h, let "XXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXX")
    show(cap io, let v)
    ret ()
}
"#;

/// A read of a body's binding before the jump.
const BEFORE_JUMP: &str = r#"module t
fn f() -> i64 {
    jp k() { let a: i64 = 5 }
    ret a
    jump k()
}
fn main(cap io: Io) -> Unit {
    let p: i64 = f()
    let s: Str = std.fmt.show[i64](let p)
    std.io.print(cap io, let s)
    ret ()
}
"#;

/// A read of a body's binding after the jump, outside a `par`.
const AFTER_JUMP: &str = r#"module t
fn f(let c: bool) -> i64 {
    jp k() { let a: i64 = 5 }
    if c { jump k() } else { jump k() }
    ret a
}
fn main(cap io: Io) -> Unit {
    let p: i64 = f(let true)
    let s: Str = std.fmt.show[i64](let p)
    std.io.print(cap io, let s)
    ret ()
}
"#;

/// A read in the branch after its jump: the body's binding is the branch's after the `par`.
const IN_BRANCH: &str = r#"module t
fn main(cap io: Io) -> Unit {
    par {
        { jp k() { let p: i64 = 5 }
          jump k()
          let q: i64 = p }
    }
    let s: Str = std.fmt.show[i64](let q)
    std.io.print(cap io, let s)
    ret ()
}
"#;

/// A read after the `par` of a binding the branch makes on one path only.
const ONE_PATH: &str = r#"module t
fn main(cap io: Io) -> Unit {
    let c: bool = lt_i64(let 2, let 1)
    par {
        { jp k() { let p: i64 = 5 }
          if c { jump k() } else { } }
    }
    let s: Str = std.fmt.show[i64](let p)
    std.io.print(cap io, let s)
    ret ()
}
"#;

/// A read after the `par` of a name two of the branch's bodies bind, one on each path.
const TWO_BODIES: &str = r#"module t
fn main(cap io: Io) -> Unit {
    let c: bool = lt_i64(let 1, let 2)
    par {
        { jp a() { let p: i64 = 5 }
          jp b() { let p: i64 = 7 }
          if c { jump a() } else { jump b() } }
    }
    let s: Str = std.fmt.show[i64](let p)
    std.io.print(cap io, let s)
    ret ()
}
"#;

/// A branch binding still owned between its join point and the jump: drop elaboration would
/// drop it at the jump, under the binding the `par` exports, so every engine refuses it.
const OWNED_BETWEEN: &str = r#"module t
fn main(cap io: Io) -> Unit {
    let h: Str = "hel"
    par {
        { jp k() { let q: i64 = 1 }
          let p: Str = std.text.concat(let h, let "lo-heap-string-from-the-top")
          jump k() }
    }
    std.io.print(cap io, let p)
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

/// `src` checks clean and prints `expected` on the interpreter, optimized Yan Core, the checked
/// machine (with leaks denied) and both native backends, and native code frees everything.
fn runs_alike(name: &str, src: &str, expected: &str) {
    let dir = common::TempDir::new(name);
    std::fs::write(dir.join("m.yir"), src).unwrap();
    let (code, _, err) = run(&dir, &["check", "m.yir"]);
    assert_eq!(code, Some(0), "{err}");
    for args in [
        &["run", "m.yir"][..],
        &["run", "--opt", "m.yir"],
        &["run", "--ub=deny-leaks", "m.yir"],
        &["run", "--backend", "machine", "--report-live", "m.yir"],
        &["run", "--backend", "cranelift", "--report-live", "m.yir"],
    ] {
        let (code, out, err) = run(&dir, args);
        assert_eq!((code, out.as_str()), (Some(0), expected), "{args:?}: {err}");
        if args.contains(&"--report-live") {
            assert!(err.contains("live: 0"), "{args:?}: {err}");
        }
    }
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
fn a_branch_let_after_its_join_point_is_what_the_par_exports() {
    runs_alike("yan-jp-own-let", OWN_LET_WINS, "3\n");
    runs_alike("yan-jp-own-let-type", OWN_LET_TYPE, "3\n");
}

#[test]
fn a_join_point_body_rebinds_an_outer_name_for_the_body_only() {
    runs_alike("yan-jp-body-scoped", BODY_SCOPED, "3\n");
}

#[test]
fn a_par_exports_what_a_branch_binds_in_a_join_point_body_on_every_path() {
    runs_alike("yan-jp-exported", EXPORTED, "5\n6\n");
    runs_alike(
        "yan-jp-heap",
        HEAP,
        "hello-heap-string-long-enough\nhel-other-heap-string-long\n",
    );
}

#[test]
fn a_join_point_body_a_branch_may_skip_drops_what_it_binds_at_its_end() {
    runs_alike("yan-jp-skipped", SKIPPED, "hel\n");
}

#[test]
fn an_exported_view_keeps_its_source_borrowed_after_the_par() {
    runs_alike(
        "yan-jp-view",
        VIEW,
        "hello-heap-string-long-enough\nhelXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXX\n",
    );
    rejected("yan-jp-view-written", VIEW_WRITTEN, "E402", "14:5");
}

#[test]
fn a_join_point_body_binding_is_out_of_scope_before_and_after_the_jump() {
    rejected("yan-jp-before", BEFORE_JUMP, "E200", "4:9");
    rejected("yan-jp-after", AFTER_JUMP, "E200", "5:9");
    rejected("yan-jp-in-branch", IN_BRANCH, "E200", "6:24");
}

#[test]
fn a_par_exports_no_join_point_binding_a_completing_path_may_lack() {
    rejected("yan-jp-one-path", ONE_PATH, "E200", "8:40");
    rejected("yan-jp-two-bodies", TWO_BODIES, "E200", "9:40");
}

#[test]
fn an_owned_branch_binding_between_its_join_point_and_the_jump_is_refused_everywhere() {
    let dir = common::TempDir::new("yan-jp-owned-between");
    std::fs::write(dir.join("m.yir"), OWNED_BETWEEN).unwrap();
    let (code, _, err) = run(&dir, &["check", "m.yir"]);
    assert_eq!(code, Some(0), "{err}");
    for args in [
        &["run", "m.yir"][..],
        &["run", "--opt", "m.yir"],
        &["run", "--ub", "m.yir"],
        &["run", "--backend", "machine", "m.yir"],
        &["run", "--backend", "cranelift", "m.yir"],
    ] {
        let (code, out, err) = run(&dir, args);
        assert_eq!((code, out.as_str()), (Some(2), ""), "{args:?}: {err}");
        assert!(
            err.contains("between a falling-through join point and its jump"),
            "{err}"
        );
    }
}
