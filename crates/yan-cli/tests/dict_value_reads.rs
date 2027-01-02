//! Native code reads a dict's value where the dict keeps it when nothing keeps the value or
//! changes the dict first (#5232), and copies it in every other place, as the interpreter does.

mod common;

use std::path::Path;
use std::process::Command;

const OUT: &str = "174 114 70
[10, 15, 20, 18, 15, 0, 1, 102]
[1, 7, 1, 3, 41, 9]
8
True 3
one uno 3
7
2 3
[71071, 71214, 71357, 71500, 71643, 71786, 70929]
";

fn run(file: &Path, backend: &str) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_yan"))
        .args(["run", "--backend", backend])
        .arg(file)
        .output()
        .expect("runs");
    assert!(
        out.status.success(),
        "{backend}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("text")
}

#[test]
fn values_read_in_place_and_values_kept_are_the_same_on_every_engine() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/dict_value_reads.yag");
    for backend in ["interp", "machine", "cranelift"] {
        assert_eq!(run(&file, backend), OUT, "{backend}");
    }
}
