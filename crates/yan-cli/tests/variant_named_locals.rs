//! A local or binder spelled like a variant of the module is that local, not the variant
//! (#4492): elaboration names it otherwise in Yan Core, where a bare name in a pattern that names
//! a variant is that variant (R1558), and keeps the written name in the name table (R519), from
//! which `yan view` prints it back and the checker's diagnostics name it.

mod common;

use std::path::PathBuf;
use std::process::{Command, Output};

const SRC: &str = "type State = Ready() | Idle()

type Shape = Circle(r: int) | Other(code: int)

def g(q: int) -> int:
    Ready = q
    return Ready

def h(o: int | None) -> int:
    match o:
        case Some(Ready):
            return Ready
        case None:
            return 0

def k(s: State) -> int:
    match s:
        case Ready():
            return 1
        case Idle():
            return 2

def loop_bind(n: int) -> int:
    total = 0
    for Ready in range(n):
        total += Ready
    return total

def loop_case(xs: list[int | None]) -> int:
    total = 0
    for x in xs:
        match x:
            case Some(Ready):
                total += Ready
            case None:
                pass
    return total

def with_fields(q: int) -> int:
    Other = q + 1
    return Other

def tup(p: tuple[State, int]) -> int:
    match p:
        case (Ready(), Idle):
            return Idle
        case (Idle(), Ready):
            return Ready + 100

def guarded(o: int | None) -> int:
    match o:
        case Some(Ready) if Ready > 3:
            return Ready
        case _:
            return -1

pub def main() uses io:
    io.print(f\"{g(3)} {h(4)} {h(None)} {k(Ready())} {k(Idle())}\")
    io.print(f\"{loop_bind(4)} {loop_case([1, None, 5])} {with_fields(1)}\")
    io.print(f\"{tup((Ready(), 7))} {tup((Idle(), 7))} {guarded(5)} {guarded(1)}\")
";

const OUT: &str = "3 4 0 1 2\n6 6 2\n7 107 5 -1\n";

/// A case binder lent twice to one call: E402, as for a binder of any name, naming it as
/// written. (Assigning it in its arm makes it mutable, R214: #4514.)
const ASSIGNED: &str = "type State = Ready() | Idle()

def two(var a: int, var b: int) -> None:
    a += b

def f(q: int | None) -> int:
    match q:
        case Some(Ready):
            two(&Ready, &Ready)
            return Ready
        case None:
            return 0
";

fn file(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-variant-named-{}", std::process::id()));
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
fn a_local_spelled_like_a_variant_checks_and_runs_on_every_backend() {
    let f = file("locals.yag", SRC);
    let out = yan(&["check", "--strict"], &f);
    assert!(
        out.status.success() && out.stdout.is_empty(),
        "{}{}",
        text(&out.stdout),
        text(&out.stderr)
    );
    for backend in ["interp", "machine", "cranelift"] {
        let out = yan(&["run", "--backend", backend], &f);
        assert!(out.status.success(), "{backend}: {}", text(&out.stderr));
        assert_eq!(text(&out.stdout), OUT, "{backend}");
    }
}

#[test]
fn view_prints_the_written_names_back() {
    let f = file("view.yag", SRC);
    let out = yan(&["view", "--as", "yag", "--strict"], &f);
    assert!(out.status.success(), "{}", text(&out.stderr));
    assert_eq!(text(&out.stdout), SRC);
    // Yan Core names each such local otherwise, so its text reads one way.
    let out = yan(&["view", "--as", "yir"], &f);
    assert!(out.status.success(), "{}", text(&out.stderr));
    let core = text(&out.stdout);
    assert!(core.contains("let _Ready: i64 = q"), "{core}");
    assert!(core.contains("Some { value: _Ready_2 } =>"), "{core}");
    assert!(!core.contains("let Ready:"), "{core}");
}

#[test]
fn a_diagnostic_names_the_local_as_written() {
    let f = file("assigned.yag", ASSIGNED);
    let out = yan(&["check"], &f);
    assert!(!out.status.success());
    let d = text(&out.stdout);
    assert!(d.contains("E402"), "{d}");
    assert!(d.contains("`Ready` is passed for mutation"), "{d}");
    assert!(!d.contains("_Ready"), "{d}");
}
