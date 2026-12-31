//! `==` and `!=` on a type with a written `impl Eq` call its `eq`, which here compares less than
//! the derived one would, and raise prints them as written (10.3, #4825).

mod common;

const FILE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/written_eq.yn");

fn yan(args: &[&str]) -> String {
    let out = std::process::Command::new(common::yan())
        .args(args)
        .arg(FILE)
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{args:?}: {err}");
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn an_equality_operator_calls_the_written_eq() {
    for backend in ["interp", "cranelift"] {
        let got = yan(&["run", "--backend", backend]);
        let want = "True False\nFalse True\nFalse True\nTrue True\nFalse\n";
        assert_eq!(got, want, "{backend}");
    }
}

#[test]
fn a_raised_equality_operator_prints_as_written() {
    let text = yan(&["view", "--strict", "--as", "yag"]);
    for part in [
        "{v == V(",
        "{v != V(",
        "{not v == v}",
        "and v != V(",
        "{p == Pair(",
        "{p != Pair(",
    ] {
        assert!(text.contains(part), "{part}: {text}");
    }
    assert!(!text.contains(".eq("), "{text}");
}
