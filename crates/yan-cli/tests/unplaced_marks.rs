//! Spellings no node claimed (#2836). Elaboration records a spelling mark or a literal spelling by
//! span and kind, and places it on the first node of the built item with both; one with no such
//! node used to be dropped, so the default spelling printed and `yan view --strict` (E279) passed.
//! The table now keeps each one, and `--strict` reports it. The sweep of the corpus found these
//! lost, each now placed: a literal that is a constructor's field, a tuple's element or a returned
//! value (`0x10`, `math.inf`), a qualified nullary variant in a tuple, a std constant named in two
//! items, and the parentheses of a tuple assigned to a tuple of targets.

mod common;

use std::process::Command;

const CANONICAL: &str = r#"@derive(Eq, Ord, Show)
type Level = Low() | High()

class P:
    n: int
    f: float

def hex() -> int:
    return 0x10

def top() -> float:
    return math.inf

def two(x: int) -> int:
    return x + 1

pub def main() uses io:
    p = P(n=0x20, f=math.inf)
    t = (Level.Low(), 0x30, math.inf)
    a, b = (two(1), two(2))
    io.print(f"{hex()} {top()} {p.n} {p.f} {t} {a} {b}")
"#;

fn yan_in(dir: &std::path::Path, args: &[&str]) -> String {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{args:?}: {err}");
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn each_spelling_reaches_its_node_and_prints_back() {
    let dir = common::TempDir::new("yan-unplaced-marks");
    std::fs::write(dir.join("m.yag"), CANONICAL).unwrap();
    assert_eq!(
        yan_in(&dir, &["view", "--as", "yag", "--strict", "m.yag"]),
        CANONICAL
    );
    // The marks change no item: the bare raise elaborates to the module's same items.
    let bare = yan_in(&dir, &["view", "--as", "yag", "--bare", "m.yag"]);
    std::fs::write(dir.join("bare.yag"), &bare).unwrap();
    let own = |f: &str| {
        yan_in(&dir, &["hash", f])
            .lines()
            .filter(|l| {
                let name = l.split('\t').next().unwrap_or("");
                ["Level", "P", "hex", "top", "two", "main"].contains(&name)
            })
            .map(|l| l.split('\t').take(2).collect::<Vec<_>>().join("\t"))
            .collect::<Vec<_>>()
    };
    assert_eq!(own("m.yag").len(), 6);
    assert_eq!(own("m.yag"), own("bare.yag"), "{bare}");
    for backend in ["interp", "cranelift"] {
        assert_eq!(
            yan_in(&dir, &["run", "--backend", backend, "m.yag"]),
            "16 inf 32 inf (Low(), 48, inf) 2 3\n",
            "{backend}"
        );
    }
}

#[test]
fn one_std_constant_in_two_items_is_placed_in_both() {
    let src = "def top() -> float:\n    v = math.inf\n    return v\n\npub def main() uses io:\n    inf = math.inf\n    io.print(f\"{inf} {top()}\")\n";
    let dir = common::TempDir::new("yan-unplaced-marks-two-items");
    std::fs::write(dir.join("m.yag"), src).unwrap();
    assert_eq!(
        yan_in(&dir, &["view", "--as", "yag", "--strict", "m.yag"]),
        src
    );
}
