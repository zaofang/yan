//! A failing `assert` panics with the same message on every backend (R885, #3087 item 1): its
//! line, and when the asserted bool was bound by a comparison both sides. A number shows as
//! `repr` shows it inside a container and any other side as its type name, except that a local
//! debug run (`yan run` at level `check`, `yan test`) shows an escaped excerpt of a text side, cut
//! at 64 chars (8.3, #4078). Native code printed a bare `assertion failed`.

mod common;

use std::path::PathBuf;
use std::process::Command;

const PROGRAM: &str = "def check(name: str, n: float) -> int:
    assert name == \"al\\\"ice\"
    assert n > 1.0
    return 1

pub def main() uses io:
    io.print(\"a\")
    r = check(\"al\\\"ice\", 0.5)
    io.print(f\"{r}\")
";

fn file() -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-assert-panic-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("assert.yag");
    std::fs::write(&file, PROGRAM).unwrap();
    file
}

/// The `panic(...)` line of a run on `backend`, with its stdout and exit status.
fn run(backend: &str) -> (String, String, Option<i32>) {
    let out = Command::new(common::yan())
        .args(["run", "--backend", backend])
        .arg(file())
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    let panic = stderr
        .lines()
        .find(|l| l.starts_with("panic("))
        .unwrap_or_else(|| panic!("no panic line on {backend}: {stderr}"))
        .to_owned();
    (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        panic,
        out.status.code(),
    )
}

#[test]
fn assert_names_the_line_and_both_sides_on_every_backend() {
    let want = "panic(assert): line 3: left is 0.5, right is 1.0";
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run(backend),
            ("a\n".to_owned(), want.to_owned(), Some(101)),
            "{backend}"
        );
    }
}

/// A short text side shows whole in a local debug run, quoted as `repr` quotes it.
#[test]
fn a_text_side_is_quoted_as_repr_on_native_backends() {
    let text = PROGRAM.replace("check(\"al\\\"ice\", 0.5)", "check(\"bob\", 2.0)");
    let dir = std::env::temp_dir().join(format!("yan-assert-text-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("assert.yag");
    std::fs::write(&file, text).unwrap();
    for backend in ["interp", "cranelift", "machine"] {
        let out = Command::new(common::yan())
            .args(["run", "--backend", backend])
            .arg(&file)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("panic(assert): line 2: left is 'bob', right is 'al\"ice'\n"),
            "{backend}: {stderr}"
        );
        assert_eq!(out.status.code(), Some(101), "{backend}");
    }
}

/// `name` holding `src` under a fresh directory, run on `backend`: its stdout, the `panic(...)`
/// line if any, and the exit status.
fn run_src(name: &str, src: &str, backend: &str) -> (String, Option<String>, Option<i32>) {
    let dir = std::env::temp_dir().join(format!(
        "yan-assert-{}-{}",
        name.replace('.', "-"),
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(name);
    std::fs::write(&file, src).unwrap();
    let out = Command::new(common::yan())
        .args(["run", "--backend", backend])
        .arg(&file)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    let panic = stderr
        .lines()
        .find(|l| l.starts_with("panic("))
        .map(str::to_owned);
    assert!(
        panic.is_some() || out.status.success(),
        "{backend}: {stderr}"
    );
    (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        panic,
        out.status.code(),
    )
}

/// Both sides are bare variants (`std.cmp.ne[Color](let Red, let Blue)`): the type comes from the
/// call, as the comparison itself takes it, and a sum shows only its type name (R796). Native
/// code refused the `assert` (`unbound name`).
#[test]
fn bare_variant_sides_are_shown_on_every_backend() {
    let src = "type Color = Red | Blue

pub def main() uses io:
    assert Color.Red != Color.Blue
    io.print(\"a\")
    assert Color.Red == Color.Blue
    io.print(\"b\")
";
    let want = "panic(assert): line 6: left is Color, right is Color";
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run_src("variants.yag", src, backend),
            ("a\n".to_owned(), Some(want.to_owned()), Some(101)),
            "{backend}"
        );
    }
}

/// A `Ptr` side shows its type name on every backend, never its address (R796, #4078): the
/// interpreter showed `Ptr(0x8)` and native code left the message without sides.
#[test]
fn a_pointer_side_shows_its_type_name() {
    let src = "module ptrs
fn main(cap io: Io) -> Unit {
    let p: Ptr[i64] = std.ptr.without_provenance[i64](let 8)
    let q: Ptr[i64] = std.ptr.without_provenance[i64](let 16)
    let same: bool = std.cmp.eq[Ptr[i64]](let p, let p)
    assert same
    let s: Str = \"a\"
    std.io.print(cap io, let s)
    let c: bool = std.cmp.eq[Ptr[i64]](let p, let q)
    assert c
    ret ()
}
";
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run_src("ptrs.yir", src, backend),
            (
                "a\n".to_owned(),
                Some("panic(assert): line 10: left is Ptr[i64], right is Ptr[i64]".to_owned()),
                Some(101)
            ),
            "{backend}"
        );
    }
}

/// `check(a, b)` asserting `a == b` on two sides of type `ty`, called with `x` and `y`.
fn sides(ty: &str, x: &str, y: &str) -> String {
    format!(
        "def check(a: {ty}, b: {ty}) -> int:
    assert a == b
    return 1

pub def main() uses io:
    r = check({x}, {y})
    io.print(f\"{{r}}\")
"
    )
}

/// The `panic(...)` line of `src` run as `name` with `args` before the file.
fn panic_line(name: &str, src: &str, args: &[&str]) -> String {
    let dir = std::env::temp_dir().join(format!(
        "yan-assert-{}-{}",
        name.replace('.', "-"),
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(name);
    std::fs::write(&file, src).unwrap();
    let out = Command::new(common::yan())
        .args(args)
        .arg(&file)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(101), "{args:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    stderr
        .lines()
        .find(|l| l.starts_with("panic("))
        .unwrap_or_else(|| panic!("no panic line: {stderr}"))
        .to_owned()
}

/// A text side longer than the bound is cut at 64 chars and names its length (8.3, #4078).
#[test]
fn a_long_text_side_is_cut_at_64_chars() {
    let src = sides("str", "\"x\" * 100", "\"y\"");
    let want = format!(
        "panic(assert): line 2: left is '{}'... (100 chars), right is 'y'",
        "x".repeat(64)
    );
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            panic_line("long.yag", &src, &["run", "--backend", backend]),
            want,
            "{backend}"
        );
    }
}

/// Control characters and bidirectional controls in a text side print as escapes, never raw, so
/// a panic line cannot move the cursor, colour the terminal or reorder itself (8.3, R1444).
#[test]
fn a_text_side_escapes_control_characters() {
    let src = sides("str", "\"a\\tb\\n\\u{1b}[31mred\\u{202e}\"", "\"ab\"");
    let want = "panic(assert): line 2: left is 'a\\tb\\n\\u{1b}[31mred\\u{202e}', right is 'ab'";
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            panic_line("ctrl.yag", &src, &["run", "--backend", backend]),
            want,
            "{backend}"
        );
    }
}

/// A collection side shows its type name in every run (R796).
#[test]
fn a_list_side_shows_its_type_name() {
    let src = sides("list[int]", "[1, 2]", "[1, 3]");
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            panic_line("list.yag", &src, &["run", "--backend", backend]),
            "panic(assert): line 2: left is List[i64], right is List[i64]",
            "{backend}"
        );
    }
}

/// Outside a local debug run a text side shows its type name only: at `--level release`, and in
/// an executable `yan build` wrote, which runs wherever it is copied (8.3, #4078).
#[test]
fn a_text_side_outside_a_local_debug_run_shows_its_type_name() {
    let src = sides("str", "\"bob\"", "\"al\\\"ice\"");
    let want = "panic(assert): line 2: left is Str, right is Str";
    assert_eq!(
        panic_line("release.yag", &src, &["run", "--level", "release"]),
        want
    );
    let dir = std::env::temp_dir().join(format!("yan-assert-exe-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (file, exe) = (dir.join("exe.yag"), dir.join("exe"));
    std::fs::write(&file, &src).unwrap();
    let built = Command::new(common::yan())
        .args(["build", "-o"])
        .arg(&exe)
        .arg(&file)
        .output()
        .unwrap();
    assert!(built.status.success(), "{built:?}");
    let out = Command::new(&exe).output().unwrap();
    assert_eq!(out.status.code(), Some(101));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(&format!("{want}\n")),
        "{out:?}"
    );
}

/// `assume(False)` outside a property test names itself on every backend (#4077): native code
/// printed the generic `assertion failed`.
#[test]
fn assume_false_outside_a_property_test_names_itself_on_every_backend() {
    let src = "import std.test

pub def main() uses io:
    test.assume(1 < 2)
    io.print(\"a\")
    test.assume(len(\"ab\") > 3)
    io.print(\"b\")
";
    let want = "panic(assert): assume(False) outside a property test";
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run_src("assume.yag", src, backend),
            ("a\n".to_owned(), Some(want.to_owned()), Some(101)),
            "{backend}"
        );
    }
}

/// A fresh empty directory for test `tag`.
fn fresh(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-assert-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Every integer type is a number of R796 and shows its value on every backend: a `bigint`
/// beyond 128 bits, an `Addr` and an arbitrary-width `i24` named only their types (#4084).
#[test]
fn every_integer_side_shows_its_value() {
    let big = sides("bigint", "bigint(2) ** 100", "bigint(3)");
    let addr = "module addrs
fn main(cap io: Io) -> Unit {
    let p: Ptr[i64] = std.ptr.without_provenance[i64](let 8)
    let q: Ptr[i64] = std.ptr.without_provenance[i64](let 16)
    let a: Addr = std.ptr.addr[i64](let p)
    let b: Addr = std.ptr.addr[i64](let q)
    let c: bool = std.cmp.eq[Addr](let a, let b)
    assert c
    ret ()
}
";
    let wide = "module wide
fn main(cap io: Io) -> Unit {
    let a: i24 = 5
    let b: i24 = 6
    let c: bool = std.cmp.eq[i24](let a, let b)
    assert c
    ret ()
}
";
    let cases = [
        (
            "big.yag",
            big.as_str(),
            "line 2: left is 1267650600228229401496703205376, right is 3",
        ),
        ("addr.yir", addr, "line 8: left is 8, right is 16"),
        ("wide.yir", wide, "line 6: left is 5, right is 6"),
    ];
    for (name, src, want) in cases {
        for backend in ["interp", "cranelift", "machine"] {
            assert_eq!(
                run_src(name, src, backend).1,
                Some(format!("panic(assert): {want}")),
                "{name} on {backend}"
            );
        }
    }
}

/// A module constant side shows as its declared type says, as a local does: the interpreter and
/// native code had no type for a constant and left the message without sides (#4084).
#[test]
fn a_module_constant_side_shows_as_its_declared_type_says() {
    let src = "module consts
const A: i64 = 1
const B: i64 = 2
const S: Str = \"x\"
fn main(cap io: Io) -> Unit {
    let s: Str = \"y\"
    let t: bool = std.cmp.eq[Str](let s, let S)
    let u: bool = eq_i64(let A, let A)
    assert u
    let s2: Str = \"a\"
    std.io.print(cap io, let s2)
    let c: bool = eq_i64(let A, let B)
    assert c
    ret ()
}
";
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run_src("consts.yir", src, backend),
            (
                "a\n".to_owned(),
                Some("panic(assert): line 13: left is 1, right is 2".to_owned()),
                Some(101)
            ),
            "{backend}"
        );
    }
    let text = src
        .replace(
            "    let u: bool = eq_i64(let A, let A)\n    assert u\n",
            "    assert t\n",
        )
        .replace("    let c: bool = eq_i64(let A, let B)\n    assert c\n", "");
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run_src("const-text.yir", &text, backend).1,
            Some("panic(assert): line 8: left is 'y', right is 'x'".to_owned()),
            "{backend}"
        );
    }
}

/// A generic function's sides show as the instance's types say on every backend: the
/// interpreter, which ran the erased body, named the type parameter (`left is T`) where native
/// code showed the values (#4084).
#[test]
fn a_generic_side_shows_as_its_instance_says() {
    let src = |call: &str| {
        format!(
            "def check[T: Eq](a: T, b: T) -> int:
    assert a == b
    return 1

pub def main() uses io:
    r = check({call})
    io.print(f\"{{r}}\")
"
        )
    };
    let cases = [
        ("1, 2", "left is 1, right is 2"),
        ("\"ab\", \"cd\"", "left is 'ab', right is 'cd'"),
        ("[1, 2], [1, 3]", "left is List[i64], right is List[i64]"),
    ];
    for (i, (call, want)) in cases.into_iter().enumerate() {
        for backend in ["interp", "cranelift", "machine"] {
            assert_eq!(
                run_src(&format!("generic{i}.yag"), &src(call), backend).1,
                Some(format!("panic(assert): line 2: {want}")),
                "{call} on {backend}"
            );
        }
    }
}

/// A tool `yan x` runs is no local debug run (R1492), even at level `check`: its text sides show
/// their type names, as an executable's do (#4084).
#[test]
fn a_tool_yan_x_runs_is_no_local_debug_run() {
    let dir = fresh("x-tool");
    std::fs::create_dir_all(dir.join("hello/src")).unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let files = [
        (
            "package.yag",
            "package: Package = Package(name=\"@t/root\", version=\"0.1.0\", members=[\"hello\"], tools=[\"@t/hello 1.0.0\"])\n",
        ),
        (
            "hello/package.yag",
            "package: Package = Package(name=\"@t/hello\", version=\"1.0.0\", bins={\"hi\": \"main\"}, capabilities=[\"io\"])\n",
        ),
        ("hello/src/main.yag", &sides("str", "\"ab\"", "\"cd\"")),
        ("src/main.yag", "main() -> unit = ()\n"),
    ];
    for (path, text) in files {
        std::fs::write(dir.join(path), text).unwrap();
    }
    let out = Command::new(common::yan())
        .args(["x", "@t/hello", "hi"])
        .current_dir(&dir)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(101), "{stderr}");
    assert!(
        stderr.contains("panic(assert): line 2: left is Str, right is Str\n"),
        "{stderr}"
    );
}

/// The MCP server's `run_tests` is a local debug run only while it runs: a later `query` in the
/// same session shows a text side by its type name, as a fresh session does. The mode was set for
/// the rest of the process (#4084).
#[test]
fn an_mcp_query_after_run_tests_is_no_local_debug_run() {
    let (dir, home) = (fresh("mcp-pkg"), fresh("mcp-home"));
    std::fs::write(
        dir.join("m.yag"),
        "def test_text():\n    s = \"ab\"\n    assert s == \"cd\"\n",
    )
    .unwrap();
    let trusted = dir.canonicalize().unwrap();
    std::fs::write(home.join("trusted"), format!("{}\n", trusted.display())).unwrap();
    let body = "def query() -> str:\n    s = \"ab\"\n    assert s == \"cd\"\n    return s\n";
    let reqs = [
        serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": "tools/call",
            "params": {"name": "run_tests", "arguments": {}}}),
        serde_json::json!({"jsonrpc": "2.0", "id": 2, "method": "tools/call",
            "params": {"name": "query", "arguments": {"body": body}}}),
    ];
    let input: String = reqs.iter().map(|r| format!("{r}\n")).collect();
    let mut child = Command::new(common::yan())
        .arg("mcp")
        .current_dir(&dir)
        .env("YAN_HOME", &home)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .unwrap();
    }
    let out = child.wait_with_output().unwrap();
    let replies: Vec<serde_json::Value> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let text = |i: usize| replies[i]["result"]["content"][0]["text"].as_str().unwrap();
    assert!(
        text(0).contains("left is 'ab', right is 'cd'"),
        "{}",
        text(0)
    );
    assert_eq!(
        text(1),
        "`query` panicked: line 3: left is Str, right is Str"
    );
}
