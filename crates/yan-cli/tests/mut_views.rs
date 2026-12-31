//! What a `MutView` borrows and what its methods change (4.5, #2996): each program prints what
//! its header says on every backend, and leaves nothing allocated in native code.

mod common;

use std::path::Path;
use std::process::Command;

#[test]
fn a_mut_view_writes_where_its_elements_lie() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/mut_views");
    for name in ["places", "sorting", "bytearrays", "open_optionals"] {
        let file = dir.join(name).with_extension("yag");
        let src = std::fs::read_to_string(&file).unwrap();
        let want: String = (src.lines().skip_while(|l| *l != "# stdout:").skip(1))
            .map_while(|l| l.strip_prefix("# "))
            .flat_map(|l| [l, "\n"])
            .collect();
        for backend in ["interp", "machine", "cranelift"] {
            let out = Command::new(common::yan())
                .args(["run", "--backend", backend, "--report-live"])
                .arg(&file)
                .output()
                .unwrap();
            let err = String::from_utf8_lossy(&out.stderr);
            let on = format!("{name} on {backend}: {err}");
            assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{on}");
            if backend == "cranelift" {
                assert!(err.contains("live: 0"), "{on}");
            }
        }
    }
}

#[test]
fn a_none_that_nothing_types_needs_an_annotation() {
    let src = "def f[T](x: T | None) -> bool:\n    return x is None\n\n\
               def main() uses io:\n    io.print(f\"{f(None)}\")\n";
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let file = dir.join("untyped_none.yag");
    std::fs::write(&file, src).unwrap();
    let out = Command::new(common::yan()).arg("check").arg(&file).output();
    let out = String::from_utf8(out.unwrap().stdout).unwrap();
    assert!(out.contains("E241") && out.contains(":5:19 "), "{out}");
}
