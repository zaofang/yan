//! `case P as n` binds `n` by `copy` where the binding is not the scrutinee's last use (R1370,
//! R769): in a guarded case, whose failed guard leaves the scrutinee to the next case (R1368),
//! and on a local read again after the `match` (#2862). Every backend agrees and frees what it
//! allocates.

mod common;

use std::process::Command;

const PROGRAM: &str = "type Tag = Word(s: str) | Many(xs: list[str]) | Empty()

def word(n: int) -> Tag:
    if n > 0:
        return Word(f\"w{n}\")
    if n < 0:
        return Many([\"a\", f\"b{n}\"])
    return Empty()

def size(t: Tag) -> int:
    match t:
        case Word(s):
            return len(s)
        case Many(xs):
            return len(xs)
        case Empty():
            return 0

def guard_reads(n: int) -> str:
    match word(n):
        case Word(_) as w if size(w) > 2:
            return f\"long {w}\"
        case Many(_) as m if size(m) > 5:
            return f\"many {m}\"
        case _ as o:
            return f\"other {o}\"

def consumes(n: int) -> Tag:
    match word(n):
        case Word(s) as w if len(s) > 2:
            return w
        case Many(xs) as m if len(xs) > 1:
            return m
        case Word(_):
            return Empty()
        case Many(_):
            return Empty()
        case Empty():
            return Empty()

def stored(n: int) -> list[Tag]:
    out: list[Tag] = []
    match word(n):
        case Word(s) as w if len(s) > 100:
            out.append(w)
        case Word(_) as w if size(w) > 100:
            out.append(w)
        case _ as z:
            out.append(z)
    return out

def local(n: int) -> str:
    x = word(n)
    a = \"\"
    match x:
        case Word(_) as w if size(w) > 2:
            a = f\"long {w}\"
        case _ as o:
            a = f\"other {o}\"
    b = \"\"
    match x:
        case Word(_) as w:
            b = f\"word {w}\"
        case Many(_):
            b = \"many\"
        case Empty():
            b = \"empty\"
    return f\"{a} | {b} | {x}\"

def looped() -> int:
    x = word(3)
    k = 0
    for i in range(2):
        match x:
            case Word(_) as w:
                k = k + size(w)
            case Many(_):
                k = k + 1
            case Empty():
                k = k + 1
    return k

pub def main() uses io:
    io.print(guard_reads(12))
    io.print(guard_reads(1))
    io.print(guard_reads(-3))
    io.print(consumes(12))
    io.print(consumes(1))
    io.print(consumes(-3))
    io.print(stored(4))
    io.print(local(12))
    io.print(local(-1))
    io.print(looped())
";

const OUT: &str = "long Word(s='w12')
other Word(s='w1')
other Many(xs=['a', 'b-3'])
Word(s='w12')
Empty()
Many(xs=['a', 'b-3'])
[Word(s='w4')]
long Word(s='w12') | word Word(s='w12') | Word(s='w12')
other Many(xs=['a', 'b-1']) | many | Many(xs=['a', 'b-1'])
4
";

fn file() -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-guarded-capture-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("guarded_capture.yag");
    std::fs::write(&file, PROGRAM).unwrap();
    file
}

#[test]
fn a_guarded_capture_leaves_the_scrutinee_to_the_next_case_on_every_backend() {
    let file = file();
    for backend in ["interp", "machine", "cranelift"] {
        let mut cmd = Command::new(common::yan());
        cmd.args(["run", "--backend", backend]);
        if backend == "cranelift" {
            cmd.arg("--report-live");
        }
        let out = cmd.arg(&file).output().unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{backend}: {err}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), OUT, "{backend}");
        if backend == "cranelift" {
            assert!(err.contains("live: 0"), "{backend}: {err}");
        }
    }
    let out = Command::new(common::yan())
        .args(["run", "--ub=deny-leaks"])
        .arg(&file)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "ub: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), OUT, "ub");
}

/// The inserted copies carry origin marks, so the cases print back as written (R565, R1370).
#[test]
fn a_copied_capture_prints_back_as_written() {
    let file = file();
    let out = Command::new(common::yan())
        .args(["view", "--strict", "--as", "yag"])
        .arg(&file)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8_lossy(&out.stdout);
    for line in [
        "        case Word(_) as w if size(w) > 2:",
        "        case Word(s) as w if len(s) > 2:",
        "        case _ as z:",
        "        case Word(_) as w:",
        "            case Word(_) as w:",
    ] {
        assert!(text.lines().any(|l| l == line), "{line:?} in\n{text}");
    }
    assert!(!text.contains("copy"), "{text}");
}
