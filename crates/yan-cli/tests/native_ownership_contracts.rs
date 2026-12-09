//! Cross-backend coverage for ownership of captures and contract values.

mod common;

use std::process::Command;

fn run(name: &str, src: &str, expected: &str) {
    let dir = std::env::temp_dir().join(format!(
        "yan-native-ownership-{}-{name}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.yir");
    std::fs::write(&file, src).unwrap();
    for backend in ["interp", "cranelift", "machine"] {
        let mut command = Command::new(common::yan());
        command.args(["run", "--backend", backend, "--report-live"]);
        if backend == "machine" {
            command.arg("--ub=deny-leaks");
        }
        let result = command.arg(&file).output().unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(result.status.success(), "{name} {backend}: {stderr}");
        assert_eq!(
            String::from_utf8_lossy(&result.stdout),
            expected,
            "{backend}"
        );
        if backend == "cranelift" {
            assert!(stderr.contains("live: 0"), "{stderr}");
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_closure_keeps_its_heap_capture_after_return() {
    run(
        "closure",
        r#"module t
fn make() -> Fn() -> i64 {
    var xs: List[i64] = std.list.new[i64]()
    std.list.append[i64](inout xs, sink 1)
    let saved: List[i64] = move xs
    let f: Fn() -> i64 = fn [let saved]() -> i64 {
        let n: i64 = std.list.len[i64](let saved)
        ret n
    }
    ret f
}
fn main(cap io: Io) -> Unit {
    let f: Fn() -> i64 = make()
    let n: i64 = f()
    let text: Str = std.fmt.show[i64](let n)
    std.io.print(cap io, let text)
    ret ()
}"#,
        "1\n",
    );
}

#[test]
fn entry_snapshot_owns_its_list_when_the_parameter_is_replaced() {
    run(
        "old",
        r#"module t
fn empty(let xs: List[i64]) -> bool {
    let n: i64 = std.list.len[i64](let xs)
    let b: bool = eq_i64(let n, let 0)
    ret b
}
fn grow(inout xs: List[i64]) -> Unit
    ensures empty(let old_xs)
{
    xs = std.list.new[i64]()
    std.list.append[i64](inout xs, sink 8)
    ret ()
}
record Bad { n: i64 }
fn rejected(inout xs: List[i64]) -> Unit fail Bad
    ensures empty(let old_xs)
{
    let e: Bad = Bad { n: 1 }
    fail e
}
fn main(cap io: Io) -> Unit {
    var xs: List[i64] = std.list.new[i64]()
    grow(inout xs)
    let r: Result[Unit, Bad] = try rejected(inout xs)
    match r {
        Ok { value: _ } => { unreachable }
        Err { error: _ } => { std.io.print(cap io, let "grew") }
    }
    ret ()
}"#,
        "grew\n",
    );
}

#[test]
fn checks_postconditions_before_owned_parameter_cleanup() {
    run(
        "post",
        r#"module t
fn singleton(let xs: List[i64]) -> bool {
    let n: i64 = std.list.len[i64](let xs)
    let b: bool = eq_i64(let n, let 1)
    ret b
}
fn check(sink xs: List[i64]) -> Unit
    ensures singleton(let xs)
{
    ret ()
}
fn main(cap io: Io) -> Unit {
    var xs: List[i64] = std.list.new[i64]()
    std.list.append[i64](inout xs, sink 7)
    check(sink xs)
    std.io.print(cap io, let "checked")
    ret ()
}"#,
        "checked\n",
    );
}
