//! Drop specialization and reuse (5.3, #4838): what the MIR of a function allocates and frees.

mod common;

use std::process::Command;

const SRC: &str = "type L = N() | C(h: int, t: L) | D(s: str, t: L)

inc(take l: L) -> L =
  match l
    N() -> N()
    C(h, t) -> C(h + 7, inc(t))
    D(s, t) -> D(s + \"!\", inc(t))

names(take l: L) -> L =
  match l
    N() -> N()
    C(h, t) -> D(\"\\(h)\", names(t))
    D(_, t) -> C(0, names(t))

first(take l: L) -> int =
  match l
    N() -> 0
    C(h, _) -> h
    D(_, _) -> 1

main() uses io =
  let l = names(inc(C(1, D(\"a\", C(2, N())))))
  io.print(\"\\(first(l))\")
";

/// The MIR text of each function of `SRC`, by name.
fn mir(f: &str) -> String {
    let dir = tempfile::tempdir().expect("a directory");
    let file = dir.path().join("reuse.yn");
    std::fs::write(&file, SRC).expect("writes");
    let out = Command::new(common::yan())
        .args(["view", "--as", "mir", "--check"])
        .arg(&file)
        .output()
        .expect("runs");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8(out.stdout).expect("text");
    let start = text.find(&format!("\"{f}\"(")).expect("the function");
    let end = start + text[start..].find("\n}").expect("its end");
    text[start..end].to_owned()
}

#[test]
fn a_rebuilt_value_allocates_and_frees_no_block() {
    for f in ["inc", "names"] {
        let text = mir(f);
        assert!(!text.contains("rt.alloc"), "{f}: {text}");
        assert!(!text.contains("rt.env_free"), "{f}: {text}");
    }
}

/// The only test of a tag is the `match` itself.
#[test]
fn a_drop_of_a_known_variant_tests_no_tag() {
    let text = mir("first");
    assert_eq!(text.matches("switch ").count(), 1, "{text}");
}

/// What is left of a value whose parts moved out of a nested block is dropped without a read of
/// what moved (#5149).
#[test]
fn a_move_out_of_a_nested_block_is_no_undefined_behavior() {
    let src = "type T = Z() | V(a: T, b: T, c: str) | W(a: T)

go(take t: T) -> T =
  match t
    W(x) ->
      match x
        V(a, b, c) -> V(a: b, b: a, c: c)
        other -> other
    other -> other

depth(t: T) -> int =
  match t
    Z() -> 0
    V(a, b, _) -> 1 + depth(a) + depth(b)
    W(a) -> depth(a)

main() uses io =
  io.print(\"\\(depth(go(W(V(a: Z(), b: W(Z()), c: \"s\")))))\")
";
    let dir = tempfile::tempdir().expect("a directory");
    let file = dir.path().join("nested.yn");
    std::fs::write(&file, src).expect("writes");
    let out = Command::new(common::yan())
        .args(["run", "--ub=deny-leaks"])
        .arg(&file)
        .output()
        .expect("runs");
    let text = String::from_utf8_lossy(&out.stdout);
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!((&*text, out.status.success()), ("1\n", true), "{err}");
}
