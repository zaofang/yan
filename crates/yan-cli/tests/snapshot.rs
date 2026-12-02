//! Snapshot tests from the command line (R302): `snap` and `snap_text` store a test's values in
//! `snapshots/<module>/<test>.<n>.yir` and `.txt`; new or changed ones fail `yan test` and write
//! `<file>.new`, `yan test --update` applies them as one patch that `yan undo` reverts, and a
//! change is reported by the field paths it touches.

use std::path::{Path, PathBuf};
use std::process::Command;

const SRC: &str = "class Item:
    name: str
    qty: int

class Order:
    id: int
    items: list[Item]
    notes: dict[str, str]

def order(qty: int) -> Order:
    return Order(id=7, items=[Item(name=\"tea\", qty=1), Item(name=\"cup\", qty=qty)], notes={\"to\": \"desk\"})

def test_order():
    snap(order(2))
    snap_text(\"total: 3\\n\")
    snap(2.0 ** -24)
";

fn package(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-snap-cli-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("m.yag"), SRC).unwrap();
    dir
}

fn yan(dir: &Path, args: &[&str]) -> (Option<i32>, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_yan"))
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    (out.status.code(), String::from_utf8(out.stdout).unwrap())
}

fn read(dir: &Path, file: &str) -> String {
    std::fs::read_to_string(dir.join(file)).unwrap()
}

#[test]
fn snapshots_are_proposed_updated_diffed_and_undone() {
    let dir = package("flow");
    let (code, out) = yan(&dir, &["test", "--no-cache"]);
    assert_eq!(code, Some(1), "{out}");
    assert!(
        out.contains("snapshot snapshots/m/test_order.1.yir is new"),
        "{out}"
    );
    assert!(
        out.contains("accept with `yan test --update --only m.test_order`"),
        "{out}"
    );
    // The literal is canonical Yan Core: records by reflection, dicts in insertion order,
    // floats shortest round-trip (#2468 at a power of two).
    assert_eq!(
        read(&dir, "snapshots/m/test_order.1.yir.new"),
        "Order { id: 7, items: [Item { name: \"tea\", qty: 1 }, Item { name: \"cup\", qty: 2 }], \
         notes: Map((\"to\", \"desk\")) }\n"
    );
    assert_eq!(read(&dir, "snapshots/m/test_order.2.txt.new"), "total: 3\n");
    assert_eq!(
        read(&dir, "snapshots/m/test_order.3.yir.new"),
        "5.960464477539063e-08\n"
    );

    let (code, out) = yan(&dir, &["test", "--update"]);
    assert_eq!(code, Some(0), "{out}");
    assert!(
        out.contains("3 snapshot files updated as one patch"),
        "{out}"
    );
    assert!(!dir.join("snapshots/m/test_order.1.yir.new").exists());
    let (code, out) = yan(&dir, &["test"]);
    assert_eq!(code, Some(0), "{out}");

    std::fs::write(
        dir.join("m.yag"),
        SRC.replace("qty=qty)]", "qty=qty + 1)]")
            .replace("\"desk\"}", "\"desk\", \"by\": \"noon\"}"),
    )
    .unwrap();
    let (code, out) = yan(&dir, &["test", "--format", "json"]);
    assert_eq!(code, Some(1), "{out}");
    let records: serde_json::Value = serde_json::from_str(&out).unwrap();
    let snaps = &records[0]["snapshots"];
    assert_eq!(snaps[0]["state"], "changed");
    assert_eq!(
        snaps[0]["changed"],
        serde_json::json!([".items[1].qty", ".notes[\"by\"] (added)"])
    );
    assert_eq!(snaps[1]["state"], "same");

    // `yan undo 3` reverts the patch: the files the update made are gone again.
    let (code, out) = yan(&dir, &["undo", "3"]);
    assert_eq!(code, Some(0), "{out}");
    assert!(!dir.join("snapshots/m/test_order.1.yir").exists());
}

#[test]
fn snap_outside_a_test_panics_on_both_backends() {
    let dir = package("run");
    std::fs::write(
        dir.join("main.yag"),
        "def main() uses io:\n    print(\"before\")\n    snap(1)\n    print(\"after\")\n",
    )
    .unwrap();
    // Native code runs no tests, so `snap` panics there as it does on the interpreter outside
    // `yan test`: kind `contract`, and nothing after it runs.
    for backend in ["interp", "cranelift"] {
        let out = Command::new(env!("CARGO_BIN_EXE_yan"))
            .args(["run", "--backend", backend, "main.yag"])
            .current_dir(&dir)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(101), "{backend}");
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            "before\n",
            "{backend}"
        );
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(err.starts_with("panic(contract): "), "{backend}: {err}");
    }
}
