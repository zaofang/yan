//! `yan view` prints a bare name as a variant without fields, `A()`, only where the name resolves
//! to one (#4513): a capitalized case binder, local or closure parameter that no sum declares, and
//! a parameter that hides a variant of its name, print as the names they are, so the view checks
//! and runs as the source does (16.5 laws 1 and 3).

mod common;

use std::path::PathBuf;
use std::process::{Command, Output};

const SRC: &str = "type State = Ready() | Idle()

def h(o: int | None) -> int:
    match o:
        case Some(Rd):
            return Rd
        case None:
            return 0

def k(q: int) -> int:
    Rd = q
    return Rd

def g(Ready: int) -> int:
    return Ready + 1

def both(Idle: int, s: State) -> int:
    match s:
        case Idle():
            return Idle
        case Ready():
            return 0

def lam(n: int) -> int:
    f = lambda Rx: Rx + n
    return f(1)

def mk() -> State:
    return Ready()

pub def main() uses io:
    io.print(f\"{h(Some(2))} {k(3)} {g(2)} {both(9, Idle())} {both(9, mk())} {lam(4)}\")
";

const OUT: &str = "2 3 3 9 0 5\n";

fn file(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-capitalized-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join(name);
    std::fs::write(&f, src).unwrap();
    f
}

fn yan(args: &[&str], f: &PathBuf) -> Output {
    Command::new(common::yan())
        .args(args)
        .arg(f)
        .output()
        .unwrap()
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

#[test]
fn a_capitalized_name_that_is_no_variant_views_as_that_name() {
    let f = file("names.yag", SRC);
    let out = yan(&["run"], &f);
    assert!(out.status.success(), "{}", text(&out.stderr));
    assert_eq!(text(&out.stdout), OUT);
    let out = yan(&["view", "--as", "yag"], &f);
    assert!(out.status.success(), "{}", text(&out.stderr));
    let view = text(&out.stdout);
    for written in [
        "case Some(Rd):",
        "return Rd\n",
        "return Ready + 1",
        "return Idle\n",
        "lambda Rx: Rx + n",
        "case Idle():",
        "return Ready()",
    ] {
        assert!(view.contains(written), "{written}: {view}");
    }
    let v = file("view.yag", &view);
    let out = yan(&["check", "--strict"], &v);
    assert!(
        out.status.success() && out.stdout.is_empty(),
        "{}{}",
        text(&out.stdout),
        text(&out.stderr)
    );
    for backend in ["interp", "cranelift"] {
        let out = yan(&["run", "--backend", backend], &v);
        assert!(out.status.success(), "{backend}: {}", text(&out.stderr));
        assert_eq!(text(&out.stdout), OUT, "{backend}");
    }
}

#[test]
fn a_let_spelled_like_a_variant_in_hand_written_core_is_refused() {
    let f = file(
        "local.yir",
        "module local\n\nsum State { Ready, Idle }\n\nfn f(let q: i64) -> i64 {\n    \
         let Ready: i64 = q\n    ret Ready\n}\n",
    );
    let out = yan(&["view", "--as", "yag"], &f);
    assert!(!out.status.success(), "{}", text(&out.stdout));
    let e = text(&out.stderr);
    assert!(e.contains("a local `Ready` spelled like a variant"), "{e}");
}
