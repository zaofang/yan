//! A std trait of the std sources through a bound and in a written impl (#2668): its functions
//! are called and typed as a module trait's are (R1246), and an impl of it has exactly its
//! methods, each with its signature (R1216).

use super::*;

pub(super) fn yn(src: &str) -> (Option<y::Module>, Vec<Diagnostic>) {
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let opts = Options {
        yn: true,
        ..Options::default()
    };
    let (m, d) = elaborate("t.yn", src, &h, opts).expect("supported");
    let clean = !d.iter().any(|d| d.code.starts_with('E'));
    (clean.then_some(m), d)
}

pub(super) fn yag(src: &str) -> Vec<Diagnostic> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    elaborate("t.yag", src, &m.expect("parses"), Options::default())
        .expect("supported")
        .1
}

/// The errors as `code line:col message`.
pub(super) fn errors(d: &[Diagnostic]) -> Vec<String> {
    d.iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| format!("{} {}:{} {}", d.code, d.span.line, d.span.col, d.message))
        .collect()
}

/// The Yan Core checker's errors, then the interpreter's output.
pub(super) fn run(src: &str) -> (Vec<String>, String) {
    let (m, d) = yn(src);
    let m = m.unwrap_or_else(|| panic!("{:#?}", errors(&d)));
    let checked = errors(&yan_check::check("t.yn", src, &m));
    if !checked.is_empty() {
        return (checked, String::new());
    }
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    (checked, String::from_utf8(out).expect("utf-8"))
}

#[test]
fn every_trait_of_the_std_sources_has_its_one_declaration() {
    // Every capability trait and the plain ones (`Concurrent`, `AsPath`, `Cli`).
    let plain = ["Concurrent", "AsPath", "Cli"];
    for tr in yan_std::registry::CAPABILITIES.iter().chain(&plain) {
        assert!(stdlib::std_trait(tr).is_some(), "{tr}");
    }
    for tr in ["Drop", "Exit", "Index", "Send", "Sync", "Nope"] {
        assert!(stdlib::std_trait(tr).is_none(), "{tr}");
    }
    let (_, sched) = stdlib::std_trait("Sched").expect("declared");
    let names: Vec<&str> = sched.sigs.iter().map(|(_, f)| f.name.as_str()).collect();
    assert_eq!(names, ["width"]);
}

#[test]
fn a_bound_on_a_std_trait_calls_its_functions() {
    let src = "type Coop = { n: int }

impl Sched for Coop
  width(self) -> int = self.n

type Odd = { n: int }

impl Fault for Odd
  maybe(self, name: str) -> bool = name.char_count() % 2 == self.n

wide[T: Sched](x: T) -> int = x.width()

twice[U: Sched](x: U) -> int = wide(x) + wide(x)

fails[F: Fault](f: F, name: str) -> str =
  if f.maybe(name)
    return \"fail \\(name)\"
  \"pass \\(name)\"

main() uses io =
  io.print(\"\\(wide(Coop(n: 3))) \\(twice(Coop(n: 4)))\")
  io.print(fails(Odd(n: 1), \"abc\"))
  io.print(fails(Odd(n: 1), \"ab\"))
";
    assert_eq!(
        run(src),
        (Vec::new(), "3 8\nfail abc\npass ab\n".to_owned())
    );
}

#[test]
fn a_call_through_a_std_bound_is_typed_by_the_declaration() {
    // `Time.now` returns `Instant` though the module names neither it nor `std.time`.
    let src = "stamp[T: Time](x: T) -> Instant = x.now()

drained[T: Io](x: T) -> str = x.read_all()

bad[T: Io](x: T) -> int = x.read_all()

nope[T: Io](x: T) -> int = x.flush()

few[T: Fault](x: T) -> bool = x.maybe()

exiting[T: Exit](x: T) -> u8 = x.code()
";
    assert_eq!(
        errors(&yn(src).1),
        [
            "E201 5:27 expected `int`, found `str`",
            "E200 7:28 no function `flush` takes a `T` first",
            "E202 9:31 missing argument `name`",
            "E017 11:32 `code` of std trait `Exit` through a bound on `T`",
        ]
    );
}

#[test]
fn a_std_handler_type_through_a_bound_whose_functions_are_called_is_e017() {
    // The handler of `pool()` is opaque: a call through the bound does not reach its operation
    // yet, directly or through a generic function that forwards its parameter (Yan Core check).
    let src = "wide[T: Sched](x: T) -> int = x.width()

twice[U: Sched](x: U) -> int = wide(x) + wide(x)

kept[T: Sched](x: T) -> T = x

main() uses io =
  let k = kept(pool())
  io.print(\"\\(twice(sequential()))\")
  io.print(\"\\(wide(pool()))\")
";
    assert_eq!(
        run(src).0,
        [
            "E017 9:15 `width` of std trait `Sched` through a bound of `twice`, \
             at the std handler type `Sched`",
            "E017 10:15 `width` of std trait `Sched` through a bound of `wide`, \
             at the std handler type `Sched`",
        ]
    );
}

#[test]
fn a_written_impl_of_a_std_trait_has_its_methods_and_signatures() {
    let src = "type Quiet = { n: int }

impl Io for Quiet
  print(self, s: str) =
    if s == \"\"
      return
  eprint(self, s: str) =
    if s == \"\"
      return
  read_line(self) -> str? = None
  read_all(self) -> str = \"quiet\"

type C = { n: int }

impl Concurrent for C
  ok(self) -> int = 1

type W = { n: int }

impl Sched for W
  width(self) -> str = \"a\"
  extra(self) -> int = 1

type Twice = { n: int }

impl Sched for Twice
  width(self) -> int = 1
  width(self) -> int = 2

type Late = { n: int }

impl Time for Late
  now(self) -> Instant = self.now()
";
    assert_eq!(
        errors(&yn(src).1),
        [
            "E298 16:3 `ok` is not a method of `Concurrent`",
            "E298 21:3 `width` does not have the signature `Sched` declares for it",
            "E298 22:3 `extra` is not a method of `Sched`",
            "E298 28:3 `width` is defined a second time",
            "E298 32:1 the impl of `Time` does not define method `monotonic`, method `sleep`, \
             method `sleep_until`",
        ]
    );
}

#[test]
fn a_written_impl_in_yan_agent_is_checked_against_the_std_declaration() {
    let src = "class Coop:\n    n: int\n\n\
               impl Sched for Coop:\n    def width(self: Self) -> str:\n        return \"a\"\n\n\
               class Odd:\n    n: int\n\n\
               impl Fault for Odd: ...\n\n\
               class Fine:\n    n: int\n\n\
               impl Fault for Fine:\n    def maybe(self: Self, name: str) -> bool:\n        \
               return name == \"x\"\n\n\
               def fails[F: Fault](f: F) -> bool:\n    return f.maybe(\"x\")\n";
    assert_eq!(
        errors(&yag(src)),
        [
            "E298 5:9 `width` does not have the signature `Sched` declares for it",
            "E298 11:1 the impl of `Fault` does not define method `maybe`",
        ]
    );
}

#[test]
fn an_impl_method_calls_a_std_trait_through_its_impl_bound() {
    // The Yan Core check reads the impl's type parameters as well as the method's own, so the
    // call is not E200 when no impl of the module defines `width` (#2691 item 5).
    let src = "trait Wide
  wide(self) -> int

type Box[T] = { h: T }

impl[T: Sched] Wide for Box[T]
  wide(self) -> int = self.h.width() * 2

main() uses io =
  io.print(\"x\")
";
    let (m, d) = yn(src);
    let m = m.unwrap_or_else(|| panic!("{:#?}", errors(&d)));
    assert_eq!(
        errors(&yan_check::check("t.yn", src, &m)),
        Vec::<String>::new()
    );
}
