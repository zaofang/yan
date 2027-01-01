//! Static handler resolution (7.3, #4839): an operation of a capability whose handler is known
//! calls the handler's method, and a function has an instance for each handler type it is called
//! with.

mod common;

use std::path::PathBuf;
use std::process::Command;

const SRC: &str = "type Odd = { n: int }

impl Fault for Odd
  maybe(self, name: str) -> bool =
    name.byte_len() % 2 == self.n

type Named = { name: str }

impl Fault for Named
  maybe(self, name: str) -> bool =
    name == self.name

@capability
trait Greet
  hello(self, name: str) -> str

type Polite = Polite()

impl Greet for Polite
  hello(self, name: str) -> str =
    \"hello \" + name

greeting() -> str uses greet =
  greet.hello(\"a\")

hit(name: str) -> bool uses fault =
  fault.maybe(name)

-- Calls itself, and `hit` in a closure that holds the handler.
count(n: int) -> int uses fault =
  if n == 0
    return 0
  let here = () -> if hit(\"abc\") then 1 else 0
  here() + count(n - 1)

draw() -> int uses rand =
  rand.below(10)

main() uses io, fault, rand =
  io.print(\"\\(count(2))\")
  with fault = Odd(n: 1)
    io.print(\"\\(count(3)) \\(hit(\"ab\"))\")
    with fault = Named(\"ab\")
      io.print(\"\\(count(3)) \\(hit(\"ab\"))\")
    io.print(\"\\(count(1)) \\(hit(\"ab\"))\")
  with greet = Polite()
    io.print(\"\\(greeting()) \\(greet.hello(\"b\"))\")
  with rand = seeded(7)
    let a = draw()
    with rand = seeded(7)
      io.print(\"\\(a == draw())\")
";

fn yan(args: &[&str]) -> String {
    let dir = tempfile::tempdir().expect("a directory");
    let file: PathBuf = dir.path().join("handlers.yn");
    std::fs::write(&file, SRC).expect("writes");
    let out = Command::new(common::yan())
        .args(args)
        .arg(&file)
        .output()
        .expect("runs");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{args:?}: {err}");
    String::from_utf8(out.stdout).expect("text")
}

#[test]
fn each_call_reaches_the_innermost_handler() {
    for backend in ["interp", "cranelift", "machine"] {
        let out = yan(&["run", "--backend", backend]);
        let want = "0\n3 False\n0 True\n1 False\nhello a hello b\nTrue\n";
        assert_eq!(out, want, "{backend}");
    }
}

#[test]
fn no_operation_of_a_known_handler_tests_which_it_is() {
    let mir = yan(&["view", "--as", "mir", "--check"]);
    // One instance for the host's `never`, one for `Odd`, one for `Named`.
    assert_eq!(mir.matches("\"hit\"(").count(), 3, "{mir}");
    // The tag of a handler written in Yan is taken off to reach it, and never tested.
    let tag = (1_i64 << 61).to_string();
    assert!(mir.contains(&format!(", {tag}")), "{mir}");
    let tests = mir.lines().filter(|l| l.contains("i64.and"));
    assert_eq!(tests.filter(|l| l.contains(&tag)).count(), 0, "{mir}");
}
