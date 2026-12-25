//! A binding a `par` branch makes with a nested `else` (`v = (f() else e -> d) else d`), with a
//! payload that is not copy, read after the `par` (#4279). 9.2 keeps a branch's bindings to
//! the end of the enclosing block; the elaborator puts the nested `else`'s join point at the top
//! of the body of the outer one, and drop elaboration dropped what that inner body bound where
//! it ended. On main the interpreter and `--opt` stopped with "not supported yet: call of
//! `std.text.concat` with these arguments", `--ub` reported ub(8) and native code read freed
//! memory. Each program prints the same on every engine, and native code frees everything.

mod common;

use std::process::Command;

/// Two `str` bindings, one from each `else` (the program of #4279).
const STR: &str = r#"def find(x: int) -> str | None fail str:
    if x > 0:
        return "five"
    if x == 0:
        return None
    fail "neg"

pub def main() uses io:
    par:
        v = (find(5) else e -> "err") else "none"
        w = (find(0) else e -> "err") else "none"
    io.print(f"got {v}")
    io.print(f"got {w}")
"#;

/// Three nested `else`s: a join point at the top of the body of one at the top of another.
const THREE: &str = r#"def find(x: int) -> str | None fail str:
    if x > 0:
        return "five"
    if x == 0:
        return None
    fail "neg"

def wrap(s: str) -> str | None fail str:
    if s == "none":
        return None
    if s == "neg":
        fail "wrapped"
    return s + "!"

pub def main() uses io:
    par:
        v = (wrap((find(5) else e1 -> "err") else "none") else e2 -> e2) else "nothing"
        w = (wrap((find(0) else e3 -> "err") else "none") else e4 -> e4) else "nothing"
        x = (wrap((find(-1) else e5 -> e5) else "none") else e6 -> e6) else "nothing"
    io.print(f"got {v} {w} {x}")
"#;

/// A nested `else` in a `match` arm of a branch, whose binding ends with the arm, beside one at the top.
const ARMS: &str = r#"def find(x: int) -> str | None fail str:
    if x > 0:
        return "five"
    if x == 0:
        return None
    fail "neg"

pub def main() uses io:
    n = 2
    par:
        match n:
            case 2:
                u = (find(-1) else e -> e) else "none"
                io.print(f"arm {u}")
            case _:
                io.print("other")
        v = (find(n) else e -> "err") else "none"
    io.print(f"got {v}")
"#;

/// The same in an `if` of a branch.
const IF: &str = r#"def find(x: int) -> str | None fail str:
    if x > 0:
        return "five"
    if x == 0:
        return None
    fail "neg"

pub def main() uses io:
    n = 3
    par:
        if n > 1:
            u = (find(n) else e -> "err") else "none"
            io.print(f"in {u}")
        v = (find(0) else e -> "err") else "none"
    io.print(f"got {v}")
"#;

/// A nested `else` assigning a binding of the enclosing block from an `if` of a branch.
const IF_ASSIGN: &str = r#"def find(x: int) -> str | None fail str:
    if x > 0:
        return "five"
    if x == 0:
        return None
    fail "neg"

pub def main() uses io:
    n = 3
    v = "init"
    par:
        if n > 1:
            v = (find(n) else e -> "err") else "none"
        w = (find(-1) else e2 -> e2) else "none"
    io.print(f"got {v} {w}")
"#;

/// A nested `else` in a loop of a branch.
const LOOP: &str = r#"def find(x: int) -> str | None fail str:
    if x > 0:
        return "five"
    if x == 0:
        return None
    fail "neg"

pub def main() uses io:
    par:
        for i in range(3):
            u = (find(i - 1) else e -> e) else "none"
            io.print(f"it {u}")
        v = (find(2) else e2 -> "err") else "none"
    io.print(f"got {v}")
"#;

/// A record payload.
const RECORD: &str = r#"class Rec:
    name: str
    n: int

def findr(x: int) -> Rec | None fail str:
    if x > 0:
        return Rec(name="five", n=x)
    if x == 0:
        return None
    fail "neg"

pub def main() uses io:
    par:
        r = (findr(5) else e1 -> Rec(name=e1, n=-1)) else Rec(name="none", n=0)
        q = (findr(-2) else e2 -> Rec(name=e2, n=-1)) else Rec(name="none", n=0)
        p = (findr(0) else e3 -> Rec(name=e3, n=-1)) else Rec(name="none", n=0)
    io.print(f"got {r.name} {r.n} {q.name} {q.n} {p.name} {p.n}")
"#;

/// A list payload.
const LIST: &str = r#"def findl(x: int) -> list[str] | None fail str:
    if x > 0:
        return ["a", "b"]
    if x == 0:
        return None
    fail "neg"

pub def main() uses io:
    par:
        xs = (findl(5) else e1 -> [e1]) else ["none"]
        ys = (findl(0) else e2 -> [e2]) else ["none"]
        zs = (findl(-1) else e3 -> [e3]) else ["none"]
    for s in xs:
        io.print(s)
    for s in ys:
        io.print(s)
    for s in zs:
        io.print(s)
"#;

/// The branches of a `par concurrent`.
const CONCURRENT: &str = r#"def find(x: int) -> str | None fail str:
    if x > 0:
        return "five"
    if x == 0:
        return None
    fail "neg"

pub def main() uses io:
    with sched = sequential():
        par concurrent:
            v = (find(5) else e1 -> "err") else "none"
            w = ((find(-1) else e2 -> e2) else "none") + "?"
        io.print(f"got {v} {w}")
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

/// `src` prints `expected` on the interpreter, optimized Yan Core, the checked machine (with
/// leaks denied) and both native backends, and native code ends with nothing live.
fn runs_alike(name: &str, src: &str, expected: &str) {
    let dir = common::TempDir::new(name);
    std::fs::write(dir.join("m.yag"), src).unwrap();
    let (code, _, err) = run(&dir, &["check", "m.yag"]);
    assert_eq!(code, Some(0), "{err}");
    for args in [
        &["run", "m.yag"][..],
        &["run", "--opt", "m.yag"],
        &["run", "--ub=deny-leaks", "m.yag"],
        &["run", "--backend", "machine", "--report-live", "m.yag"],
        &["run", "--backend", "cranelift", "--report-live", "m.yag"],
    ] {
        let (code, out, err) = run(&dir, args);
        assert_eq!((code, out.as_str()), (Some(0), expected), "{args:?}: {err}");
        if args.contains(&"--report-live") {
            assert!(err.contains("live: 0"), "{args:?}: {err}");
        }
    }
}

#[test]
fn a_str_bound_by_a_nested_else_in_a_par_branch_lives_after_it() {
    runs_alike("yan-par-else-str", STR, "got five\ngot none\n");
}

#[test]
fn three_nested_elses_in_a_par_branch_bind_for_it() {
    runs_alike("yan-par-else-three", THREE, "got five! nothing wrapped\n");
}

#[test]
fn a_nested_else_in_a_match_arm_of_a_branch_ends_with_the_arm() {
    runs_alike("yan-par-else-arm", ARMS, "arm neg\ngot five\n");
}

#[test]
fn a_nested_else_in_an_if_of_a_branch_ends_with_the_if() {
    runs_alike("yan-par-else-if", IF, "in five\ngot none\n");
}

#[test]
fn a_nested_else_in_an_if_of_a_branch_assigns_the_outer_binding() {
    runs_alike("yan-par-else-assign", IF_ASSIGN, "got five neg\n");
}

#[test]
fn a_nested_else_in_a_loop_of_a_branch_ends_with_each_iteration() {
    runs_alike(
        "yan-par-else-loop",
        LOOP,
        "it neg\nit none\nit five\ngot five\n",
    );
}

#[test]
fn a_record_bound_by_a_nested_else_in_a_par_branch_lives_after_it() {
    runs_alike("yan-par-else-record", RECORD, "got five 5 neg -1 none 0\n");
}

#[test]
fn a_list_bound_by_a_nested_else_in_a_par_branch_lives_after_it() {
    runs_alike("yan-par-else-list", LIST, "a\nb\nnone\nneg\n");
}

#[test]
fn a_nested_else_in_a_par_concurrent_branch_lives_after_it() {
    runs_alike("yan-par-else-concurrent", CONCURRENT, "got five neg?\n");
}
