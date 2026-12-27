//! `sum` of `bigint`s is an exact `bigint` on every backend, and native code frees each
//! partial total (#3566).

mod common;

use std::process::Command;

const PROGRAM: &str = "def total[T: Num](xs: list[T]) -> T:
    return xs.iter().sum()

def main() uses io:
    xs = [1, 2]
    s = sum([bigint(x) for x in xs])
    print(s)
    print(s <= bigint(100))
    e: list[bigint] = []
    print(sum(e) == bigint(0))
    m = bigint(9223372036854775807)
    print(sum([m.copy(), m.copy(), bigint(3)]))
    print([m, bigint(1)].iter().sum())
    print(total(e) == bigint(0))
    print(total([bigint(2), bigint(5)]))
";

const OUT: &str = "3\nTrue\nTrue\n18446744073709551617\n9223372036854775808\nTrue\n7\n";

fn run(backend: &str) -> String {
    let dir = std::env::temp_dir().join(format!("yan-bigint-sum-{backend}"));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("bigint_sum.yag");
    std::fs::write(&file, PROGRAM).unwrap();
    let out = Command::new(common::yan())
        .args(["run", "--backend", backend, "--report-live"])
        .arg(&file)
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{backend}: {err}");
    if backend == "cranelift" {
        assert!(err.contains("live: 0"), "{err}");
    }
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn a_bigint_sum_agrees_on_every_backend() {
    for b in ["interp", "machine", "cranelift"] {
        assert_eq!(run(b), OUT, "{b}");
    }
}
