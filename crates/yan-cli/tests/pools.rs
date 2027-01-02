//! The pools of `std.collections` (5.6, RFC 0263).

mod common;

use std::path::Path;
use std::process::Command;

const USE: &str = r#"
main() uses io =
  var p: POOL
  let first = p.insert("a")
  let _ = p.remove(first)
  let second = p.insert("b")
  io.print("\(second.index) \(second.generation) \(p.has(first))")
  let _ = p.remove(second)
  io.print("\(p.has(second)) \(p.remove(second)) \(p.len())")
  let third = p.insert("c")
  let fourth = p.insert("d")
  io.print("\(third.index) \(fourth.index) \(p.has(second)) \(p.get(third)) \(p.get(fourth))")
"#;

/// A slot that was emptied as often as a generation counts holds no value again, so that no
/// handle is given out twice (R1671). The sources of each pool, with a last generation of 1.
#[test]
fn a_slot_at_the_last_generation_retires() {
    let lib = Path::new(env!("CARGO_MANIFEST_DIR")).join("../yan-std/lib/alloc");
    let source = |name: &str| std::fs::read_to_string(lib.join(name)).expect("a source of std");
    let all = source("collections.yn");
    let part = |from: &str, to: &str| {
        let at = |s: &str| all.find(s).unwrap_or_else(|| panic!("`{s}`"));
        &all[at(from)..at(to)]
    };
    let shared = [
        &all[..all
            .find("--- A pool without values.")
            .expect("`dense_pool`")],
        &all[all.find("--- `v` in the").expect("`exchange`")..],
    ]
    .join("\n");
    let dense = part(
        "--- A pool without values.",
        "--- A pool without values, whose",
    );
    let slots = part("--- A pool without values, whose", "--- `v` in the");
    let pool = source("collections/pool.yn");
    // Only std yields the value of an option as a place (R1699).
    let (at, rest) = (
        pool.find("--- The value that `h` names").expect("`at`"),
        pool.find("--- The handles of").expect("`handles`"),
    );
    let dir = tempfile::tempdir().expect("a directory");
    for (made, source, of) in [
        (
            dense,
            source("collections/dense_pool.yn"),
            "DensePool[str] = dense_pool()",
        ),
        (
            slots,
            [&pool[..at], &pool[rest..]].concat(),
            "Pool[str, str] = pool()",
        ),
    ] {
        let text = [&shared, made, &source, &USE.replace("POOL", of)]
            .join("\n")
            .replace("collections.", "")
            .replace("@since(\"1.0\")\n", "")
            .replace(
                "last_generation() -> u32 = 4294967295",
                "last_generation() -> u32 = 1",
            );
        let file = dir.path().join("pool.yn");
        std::fs::write(&file, text).expect("the program");
        for backend in ["interp", "cranelift", "machine"] {
            assert_eq!(
                run(&file, backend),
                "0 1 False\nFalse None 0\n1 2 False c d\n",
                "{of}"
            );
        }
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
