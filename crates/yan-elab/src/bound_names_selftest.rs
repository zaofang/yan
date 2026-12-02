//! A bound that names no trait is E200, once per bound (#2140 item 9).

use super::*;

fn yn(src: &str) -> Vec<Diagnostic> {
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let opts = Options {
        yn: true,
        ..Options::default()
    };
    elaborate("t.yn", src, &h, opts).expect("supported").1
}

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
fn every_bound_that_names_no_trait_is_e200_once() {
    let src = "trait Shown
  text(self) -> str
  pick[U: Lost1](self, u: U) -> U

type P = { v: int }

impl Shown for P
  text(self) -> str = \"p\"
  pick[U: Lost2](self, u: U) -> U = u

one[T: Nope](x: T) -> T = x

path[T: nomod.Shown](x: T) -> T = x

second[T: Shown + Gone](x: T) -> T = x

args[T: Wants[int]](x: T) -> T = x

type Box[T: Lost3] = { item: T }

type Opt[T: Lost4] = Has(v: T) | Not()

impl[T: Lost5] Shown for Box[T]
  text(self) -> str = \"b\"
  pick[U: Shown](self, u: U) -> U = u
";
    let got = errors(&yn(src));
    let want = [
        "E200 3:3 unresolved trait `Lost1`",
        "E200 9:3 unresolved trait `Lost2`",
        "E200 11:1 unresolved trait `Nope`",
        "E200 13:1 unresolved trait `nomod.Shown`",
        "E200 15:1 unresolved trait `Gone`",
        "E200 17:1 unresolved trait `Wants`",
        "E200 19:1 unresolved trait `Lost3`",
        "E200 21:1 unresolved trait `Lost4`",
        "E200 23:1 unresolved trait `Lost5`",
    ];
    for w in want {
        assert_eq!(got.iter().filter(|g| *g == w).count(), 1, "{w}: {got:#?}");
    }
    // `Box[T]` with `T: Lost5` does not meet `T: Lost3`; nothing else is reported.
    let rest: Vec<_> = got.iter().filter(|g| !want.contains(&g.as_str())).collect();
    assert!(rest.iter().all(|g| g.starts_with("E221 ")), "{rest:#?}");
}

#[test]
fn a_bound_in_yan_agent_that_names_no_trait_is_e200() {
    let src = "class Pt[T: Lost]:\n    x: T\n\n\
               def f[T: Eq, U: Nope](x: T, u: U) -> U:\n    return u\n";
    assert_eq!(
        errors(&yag(src)),
        [
            "E200 1:1 unresolved trait `Lost`",
            "E200 4:5 unresolved trait `Nope`"
        ]
    );
}

#[test]
fn a_bound_on_a_trait_declared_later_or_derivable_is_accepted() {
    let src = "early[T: Late + Eq + Ord + Hash](x: T) -> T = x

type Box[T: Late] = { item: T }

trait Late
  late(self) -> int

trait Sub: Late + Show
  sub(self) -> int

main() uses io =
  io.print(\"ok\")
";
    assert_eq!(errors(&yn(src)), Vec::<String>::new());
}

#[test]
fn a_derived_impl_does_not_report_its_type_bound_again() {
    let src = "trait Tag
  tag(self) -> int
  derived
    tag(self) -> int = 7

@derive(Tag)
type Pair[T: Nope] = { a: T, b: T }
";
    assert_eq!(errors(&yn(src)), ["E200 6:1 unresolved trait `Nope`"]);
}

#[test]
fn an_impl_of_a_trait_nothing_declares_is_e200_once() {
    let src = "trait Shown
  text(self) -> str

type P = { v: int }

type Q = { v: int }

type R = { v: int }

type Box[T] = { item: T }

impl Nope for P
  text(self) -> str = \"p\"

impl Wants[int] for Q
  text(self) -> str = \"q\"

impl nomod.Gone for R
  text(self) -> str = \"r\"

impl[T: Shown] Lost for Box[T]
  text(self) -> str = \"b\"

impl Shown for P
  text(self) -> str = \"shown\"
";
    assert_eq!(
        errors(&yn(src)),
        [
            "E200 12:1 unresolved trait `Nope`",
            "E200 15:1 unresolved trait `Wants`",
            "E200 18:1 unresolved trait `nomod.Gone`",
            "E200 21:1 unresolved trait `Lost`",
        ]
    );
}

#[test]
fn an_impl_in_yan_agent_of_a_trait_nothing_declares_is_e200() {
    let src = "class P:\n    x: int\n\n\
               impl Nope for P:\n    def f(self: Self) -> int:\n        return 1\n\n\
               impl Gone[int] for P:\n    def g(self: Self) -> int:\n        return 2\n";
    assert_eq!(
        errors(&yag(src)),
        [
            "E200 4:1 unresolved trait `Nope`",
            "E200 8:1 unresolved trait `Gone`"
        ]
    );
}

#[test]
fn an_impl_of_a_trait_declared_later_or_by_std_is_accepted() {
    let src = "type P = { v: int }

impl Late for P
  late(self) -> int = 1

trait Late
  late(self) -> int

type Bad = { msg: str }

impl Exit for Bad
  code(self) -> u8 = 3

main() uses io =
  io.print(\"ok\")
";
    assert_eq!(errors(&yn(src)), Vec::<String>::new());
    let src = "class H:\n    n: int\n\n\
               impl Sched for H:\n    def width(self: Self) -> int:\n        return 1\n\n\
               impl Concurrent for H: ...\n\n\
               def main() uses io:\n    io.print(\"ok\")\n";
    assert_eq!(errors(&yag(src)), Vec::<String>::new());
}
