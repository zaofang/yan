//! Top-level values (RFC 0139): a top-level `Lazy` becomes the Yan Core `lazy` item and runs
//! its initializer once, at the first `force()`; a top-level value with interior mutability is
//! E344.

use super::*;

/// The error codes of `src` after elaboration and the check, and the elaborated module.
fn checked(src: &str) -> (Vec<String>, Option<yan_core::ast::Module>) {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (y, mut d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("elaborates");
    if d.iter().all(|d| d.severity != yan_diag::Severity::Error) {
        d.extend(yan_check::check("t.yag", src, &y));
    }
    let codes = d
        .into_iter()
        .filter(|d| d.severity == yan_diag::Severity::Error)
        .map(|d| d.code)
        .collect();
    (codes, Some(y))
}

fn run(src: &str) -> String {
    let (codes, y) = checked(src);
    assert!(codes.is_empty(), "{codes:?}");
    let mut out = Vec::new();
    yan_interp::run(&y.expect("elaborated"), &mut out).expect("runs");
    String::from_utf8(out).expect("utf-8")
}

const PRIMES: &str = "\
def make_primes() -> list[int]:
    return [2, 3, 5]


primes: Lazy[list[int]] = Lazy[list[int]](make_primes)
";

#[test]
fn a_top_level_lazy_is_a_lazy_item() {
    let (codes, y) = checked(PRIMES);
    assert!(codes.is_empty(), "{codes:?}");
    let y = y.expect("elaborated");
    let lazy = y.items.iter().find_map(|i| match &i.kind {
        yan_core::ast::ItemKind::Lazy(l) => Some(l),
        _ => None,
    });
    let l = lazy.expect("a lazy item");
    assert_eq!(l.path, ["primes"]);
    assert_eq!(l.init, ["make_primes"]);
    assert_eq!(yan_core::type_text(&l.ty), "List[i64]");
}

#[test]
fn force_reads_a_copy_of_the_value() {
    let src = format!(
        "{PRIMES}
def main() uses io:
    xs = primes.force()
    xs.append(7)
    print(len(xs))
    print(len(primes.force()))
    par:
        print(primes.force()[0])
        print(sum(primes.force()))
"
    );
    assert_eq!(run(&src), "4\n3\n2\n10\n");
}

#[test]
fn a_top_level_lazy_is_read_by_force_alone() {
    let value = format!(
        "{PRIMES}
def take(l: Lazy[list[int]]) -> int:
    return len(l.force())


def main() uses io:
    print(take(primes))
"
    );
    assert_eq!(checked(&value).0, ["E017"]);
    let not_a_function = "def make(n: int) -> list[int]:\n    return [n]\n\n\nxs: Lazy[list[int]] = Lazy[list[int]](make)\n";
    assert_eq!(checked(not_a_function).0, ["E017"]);
    let wrong = "def make() -> list[str]:\n    return []\n\n\nxs: Lazy[list[int]] = Lazy[list[int]](make)\n";
    assert_eq!(checked(wrong).0, ["E201"]);
}

#[test]
fn a_top_level_value_with_interior_mutability_is_e344() {
    for decl in [
        "n: Atomic[int] = Atomic[int](0)",
        "c: Cell[int] = Cell[int](0)",
        "o: Once[int] = Once[int]()",
        "m: Mutex[int] = Mutex[int](0)",
    ] {
        assert_eq!(checked(&format!("{decl}\n")).0, ["E344"], "{decl}");
    }
    let held = "class Guarded:\n    m: Mutex[int]\n\n\ndef make() -> Guarded:\n    return Guarded(m=Mutex[int](0))\n\n\ng: Lazy[Guarded] = Lazy[Guarded](make)\n";
    assert_eq!(checked(held).0, ["E344"]);
}

#[test]
fn a_top_level_lazy_initializer_uses_no_capability_but_alloc() {
    let src = "def make() -> list[int] uses io:\n    print(1)\n    return [1]\n\n\nxs: Lazy[list[int]] = Lazy[list[int]](make)\n";
    assert_eq!(checked(src).0, ["E714"]);
}
