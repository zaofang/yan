//! A float is never a `dict` key or `set` element (7.7, R344): E221 wherever such a type is
//! written or built, once per place (#2892 item 1).

use super::*;

fn yag(src: &str) -> Vec<Diagnostic> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    elaborate("t.yag", src, &m.expect("parses"), Options::default())
        .expect("supported")
        .1
}

/// The errors as `code line:col message`.
fn errors(d: &[Diagnostic]) -> Vec<String> {
    d.iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| format!("{} {}:{} {}", d.code, d.span.line, d.span.col, d.message))
        .collect()
}

#[test]
fn a_float_key_or_element_is_e221_at_every_place() {
    let src = "class P:
    x: float

class Q:
    k: dict[tuple[int, float], int]

def mk[K](k: K) -> dict[K, int]:
    return {k: 1}

def take(d: dict[float32, int]) -> int:
    return len(d)

pub def main() uses io:
    a = {1.0: 2}
    b = {(1, 2.5): 3}
    c: dict[float, int] = {}
    d = {v for v in [1.0, 2.0]}
    e = {v: 1 for v in [1.0]}
    f = {P(x=1.0): 1}
    g = mk(1.5)
    h: list[set[float | None]] = []
    ok = {1: 1.0}
    fine = mk(1)
    print(f\"{a} {b} {c} {d} {e} {f} {g} {h} {ok} {fine}\")
";
    let got = errors(&yag(src));
    let hash = |t: &str| format!("`{t}` does not implement `Hash`");
    let want: Vec<String> = [
        ("5:8", "tuple[int, float]"),
        ("10:10", "float32"),
        ("14:9", "float"),
        ("15:9", "tuple[int, float]"),
        ("16:5", "float"),
        ("17:9", "float"),
        ("18:9", "float"),
        ("19:9", "P"),
        ("20:9", "float"),
        ("21:5", "float | None"),
    ]
    .iter()
    .map(|(at, t)| format!("E221 {at} {}", hash(t)))
    .collect();
    assert_eq!(got, want);
    let d = yag(src);
    assert!(
        d.iter()
            .filter(|d| d.code == "E221")
            .all(|d| d.notes.iter().any(|n| n.contains("sorted_dict"))),
        "{d:#?}"
    );
}

/// A type whose field grows its own argument (`G[T]` holding `G[List[T]]`) meets a new
/// instance at every level; the walk ends, and only the instance that holds a float is refused
/// (#4267).
#[test]
fn a_type_that_grows_its_argument_ends_the_float_walk() {
    let src = "@derive(Eq, Hash)
type G[T] = Leaf(v: T) | Node(g: G[List[T]])

floats(s: Set[G[float]]) -> int = len(s)

ints(s: Set[G[int]]) -> int = len(s)
";
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, _) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    let opts = Options {
        yn: true,
        ..Options::default()
    };
    let (_, d) = elaborate("t.yn", src, &h, opts).expect("elaborates");
    let lines: Vec<u32> = (d.iter())
        .filter(|d| d.code == "E221")
        .map(|d| d.span.line)
        .collect();
    assert_eq!(lines, [4], "{:?}", errors(&d));
}

/// A type that names itself in the argument of a field's type (`City` with a list of `H[City]`)
/// ends the float walk too, and a float is found in such a type wherever it stands (#5153).
#[test]
fn a_type_that_names_itself_in_an_argument_ends_the_float_walk() {
    let src = "@derive(Eq, Hash)
type H[T] = { index: int }

@derive(Eq, Hash)
type B[T] = Held(v: T) | Free()

@derive(Eq)
type Town = { near: List[B[Town]], area: float }

@derive(Eq)
type City = { name: str, roads: List[H[City]] }

cities(s: Set[H[City]]) -> int = len(s)

towns(s: Set[B[Town]]) -> int = len(s)
";
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, _) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    let opts = Options {
        yn: true,
        ..Options::default()
    };
    let (_, d) = elaborate("t.yn", src, &h, opts).expect("elaborates");
    let lines: Vec<u32> = (d.iter())
        .filter(|d| d.code == "E221")
        .map(|d| d.span.line)
        .collect();
    assert_eq!(lines, [15], "{:?}", errors(&d));
}
