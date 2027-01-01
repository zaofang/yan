//! The pools of `std.collections` (5.6, RFC 0263).

mod common;

use std::path::Path;
use std::process::Command;

const USE: &str = r#"
main() uses io =
  var p: DensePool[str] = dense_pool()
  let first = p.insert("a")
  let _ = p.remove(first)
  let second = p.insert("b")
  io.print("\(second.index) \(second.generation) \(p.has(first))")
  let _ = p.remove(second)
  io.print("\(p.has(second)) \(p.remove(second)) \(p.len())")
  let third = p.insert("c")
  let fourth = p.insert("d")
  io.print("\(third.index) \(fourth.index) \(p.has(second)) \(p.at(third)) \(p.at(fourth))")
"#;

/// A slot that was emptied as often as a generation counts holds no value again, so that no
/// handle is given out twice (R1671). The sources of the pool, with a last generation of 1.
#[test]
fn a_slot_at_the_last_generation_retires() {
    let lib = Path::new(env!("CARGO_MANIFEST_DIR")).join("../yan-std/lib/alloc");
    let source = |name: &str| std::fs::read_to_string(lib.join(name)).expect("a source of std");
    let all = source("collections.yn");
    // The constructor of `Pool` is the one item that the other source declares.
    let (start, end) = (
        all.find("--- A pool without values, whose"),
        all.find("--- `v` in the"),
    );
    let text = [
        &all[..start.expect("`pool`")],
        &all[end.expect("`exchange`")..],
        &source("collections/dense_pool.yn"),
        USE,
    ]
    .join("\n")
    .replace("collections.", "")
    .replace("@since(\"1.0\")\n", "")
    .replace(
        "last_generation() -> u32 = 4294967295",
        "last_generation() -> u32 = 1",
    );
    let dir = tempfile::tempdir().expect("a directory");
    let file = dir.path().join("pool.yn");
    std::fs::write(&file, text).expect("the program");
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run(&file, backend),
            "0 1 False\nFalse None 0\n1 2 False c d\n"
        );
    }
}

fn run(file: &Path, backend: &str) -> String {
    let out = Command::new(common::yan())
        .args(["run", "--backend", backend])
        .arg(file)
        .output()
        .expect("yan runs");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{backend}: {err}");
    String::from_utf8(out.stdout).expect("text")
}
