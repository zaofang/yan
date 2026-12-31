//! A call through a bound (10.2, 17.2): the bound's method is found before a function of the
//! module of the same name and names its trait in Yan Core (#2679), and a method's own type
//! parameters are not read as the caller's (#2691 item 3).

use crate::std_traits_selftest::{errors, run, yag, yn};

const SHADOWED: &str = "trait Same
  same(self, other: Self) -> bool

type P = { v: int }

impl Same for P
  same(self, other: P) -> bool = self.v == other.v

same(a: int, b: int) -> bool = a == b + 1

eq2[T: Same](x: T, y: T) -> bool = x.same(y)

main() uses io =
  let p = P(v: 3)
  io.print(\"\\(eq2(p, P(v: 3))) \\(p.same(P(v: 4))) \\(same(2, 1))\")
";

#[test]
fn a_bound_method_is_found_before_a_function_of_the_module() {
    assert_eq!(run(SHADOWED), (Vec::new(), "True False True\n".to_owned()));
    let (_, d) = yn(SHADOWED);
    let w: Vec<String> = d
        .iter()
        .filter(|d| d.code == "W819")
        .map(|d| format!("{}:{} {}", d.span.line, d.span.col, d.message))
        .collect();
    assert_eq!(
        w,
        [
            "11:36 the method `same` of `T` hides this module's `same`, which `same(...)` still calls",
            "15:34 the method `same` of `P` hides this module's `same`, which `same(...)` still calls",
        ]
    );
}

#[test]
fn a_call_through_a_bound_names_its_trait_in_yan_core() {
    let (m, d) = yn(SHADOWED);
    let m = m.unwrap_or_else(|| panic!("{:#?}", errors(&d)));
    let text = yan_core::print(&m);
    assert!(text.contains("= Same.same(let x, let y)"), "{text}");
    assert!(text.contains("= P.same(let p, "), "{text}");
}

#[test]
fn a_bound_method_is_found_before_a_function_in_yan_agent() {
    let src = "trait Same:\n    def same(self: Self, other: Self) -> bool: ...\n\n\
               class P:\n    v: int\n\n\
               impl Same for P:\n    def same(self: P, other: P) -> bool:\n        \
               return self.v == other.v\n\n\
               def same(a: int, b: int) -> bool:\n    return a == b\n\n\
               def eq2[T: Same](x: T, y: T) -> bool:\n    return x.same(y)\n";
    assert_eq!(errors(&yag(src)), Vec::<String>::new());
}

#[test]
fn a_method_type_parameter_is_not_the_callers() {
    // `choice[T]` called from `pick[T: Picker]` with a `List[str]` returns `str`, not the
    // caller's `T`, through a bound and through a generic impl alike.
    let src = "trait Picker
  choice[T](self, xs: List[T]) -> T

type R = { k: int }

impl Picker for R
  choice[T](self, xs: List[T]) -> T = xs[self.k].copy()

type Box[A] = { a: A, k: int }

impl[A] Picker for Box[A]
  choice[T](self, xs: List[T]) -> T = xs[self.k].copy()

pick[T: Picker](r: T, xs: List[str]) -> str = r.choice(xs)

boxed[T](b: Box[T], xs: List[str]) -> str = b.choice(xs)

main() uses io =
  io.print(pick(R(k: 1), [\"a\", \"b\"]))
";
    assert_eq!(run(src), (Vec::new(), "b\n".to_owned()));
}

#[test]
fn a_method_of_a_type_with_no_path_names_its_trait_in_yan_core() {
    // A generic record, a scalar and a list, as a place and as a literal (#4803).
    let src = "trait Doer
  both(self) -> int

type Box2[T] = { v: T }

impl[T] Doer for Box2[T]
  both(self) -> int = 1

impl Doer for int
  both(self) -> int = 2

impl Doer for List[int]
  both(self) -> int = 3

both[T](x: Box2[T]) -> int = 0

all(b: Box2[int], n: int, l: List[int]) -> int =
  b.both() + n.both() + l.both() + [n].both() + (n + 1).both() + both(b)
";
    let (m, d) = yn(src);
    let m = m.unwrap_or_else(|| panic!("{:#?}", errors(&d)));
    let text = yan_core::print(&m);
    assert_eq!(text.matches("= Doer.both(let ").count(), 5, "{text}");
    assert_eq!(text.matches("= both[i64](let b)").count(), 1, "{text}");
}

#[test]
fn a_function_still_takes_a_literal_as_written() {
    // No impl gives `List[int]` a `mean2`, so the literal is a `List[float]` as the function asks.
    let src = "mean2(xs: List[float]) -> float = xs[0] / 2.0

main() uses io = io.print(\"\\([1, 2].mean2())\")
";
    assert_eq!(run(src), (Vec::new(), "0.5\n".to_owned()));
}

const TWO_TRAITS: &str = "trait A
  go(self) -> int

trait B
  go(self, tail: int) -> str

type P = { v: int }

impl A for P
  go(self) -> int = self.v

impl B for P
  go(self, tail: int) -> str = \"b\\(tail)\"

through_a[T: A](x: T) -> int = x.go()

through_b[T: B](x: T) -> str = x.go(2)
";

#[test]
fn each_impl_is_checked_against_its_own_trait() {
    // Both impls give `P` a `go`, with two signatures (#4804).
    let main = "\nmain() uses io = io.print(\"\\(through_a(P(v: 1))) \\(through_b(P(v: 1)))\")\n";
    let src = format!("{TWO_TRAITS}{main}");
    assert_eq!(run(&src), (Vec::new(), "1 b2\n".to_owned()));
}

#[test]
fn a_call_that_two_traits_could_answer_is_e250() {
    let calls = "\none(p: P) -> int = p.go()\n\ntwo[T: A + B](x: T) -> int = x.go()\n";
    let (_, d) = yn(&format!("{TWO_TRAITS}{calls}"));
    let got: Vec<_> = (d.iter())
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code.as_str(), d.span.line, d.span.col))
        .collect();
    assert_eq!(got, [("E250", 19, 22), ("E250", 21, 32)]);
}
