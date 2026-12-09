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
    // Every capability trait and the plain ones (`Concurrent`, `AsPath`, `Cli`, `Exit`).
    let plain = ["Concurrent", "AsPath", "Cli", "Exit"];
    for tr in yan_std::registry::CAPABILITIES.iter().chain(&plain) {
        assert!(stdlib::std_trait(tr).is_some(), "{tr}");
    }
    for tr in ["Drop", "Index", "Send", "Sync", "Nope"] {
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

wrong[T: Exit](x: T) -> int = x.code()

gone[T: Drop](var x: T) = x.drop()
";
    // `Exit` is declared in `std.result` (#2691 item 2); `Drop` has no declaration yet.
    assert_eq!(
        errors(&yn(src).1),
        [
            "E201 5:27 expected `int`, found `str`",
            "E200 7:28 no function `flush` takes a `T` first",
            "E202 9:31 missing argument `name`",
            "E201 13:31 expected `int`, found `u8`",
            "E017 15:27 `drop` of std trait `Drop` through a bound on `T`",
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

#[test]
fn exit_is_declared_in_the_std_sources() {
    // `Exit` is read from its declaration in `std.result` (#2691 item 2): a call through
    // `T: Exit` is typed by it and a written impl is checked against it (R430, R1216).
    let src = "type Bad = { msg: str }

impl Exit for Bad
  code(self) -> u8 = 3

status[T: Exit](x: T) -> u8 = x.code()

main() uses io =
  io.print(\"\\(status(Bad(msg: \"a\")))\")
";
    assert_eq!(run(src), (Vec::new(), "3\n".to_owned()));
    let src = "type Worse = { msg: str }

impl Exit for Worse
  code(self) -> int = 4
  name(self) -> str = self.msg
";
    assert_eq!(
        errors(&yn(src).1),
        [
            "E298 4:3 `code` does not have the signature `Exit` declares for it",
            "E298 5:3 `name` is not a method of `Exit`",
        ]
    );
}

#[test]
fn a_dyn_of_a_std_trait_calls_its_functions() {
    // `dyn Sched` names the std trait's declaration, as a bound on it does (#2691 item 6); the
    // call names the trait (R1343) and dispatches on the boxed value.
    let src = "type Coop = { n: int }

impl Sched for Coop
  width(self) -> int = self.n

type Wide = { n: int }

impl Sched for Wide
  width(self) -> int = self.n * 10

widths(xs: List[dyn Sched]) -> int =
  var t = 0
  for x in xs
    t = t + x.width()
  t

main() uses io =
  let a = Coop(n: 3) as dyn Sched
  let b = Wide(n: 4) as dyn Sched
  io.print(\"\\(widths([a, b]))\")
";
    assert_eq!(run(src), (Vec::new(), "43\n".to_owned()));
}

#[test]
fn a_dyn_of_a_std_trait_is_object_safe_and_of_a_written_impl() {
    // Object safety is the one rule of R1005 (E333); a std handler's own type cannot reach its
    // operations through `dyn` yet (E017, #2691 item 1); a std trait with no declaration
    // (`Drop`) names no trait a `dyn` may name (E200).
    let src = "type C = { n: int }

impl Concurrent for C

held(x: dyn Drop) -> int = 1

main() uses io =
  let r = seeded(1) as dyn Rand
  let s = sequential() as dyn Sched
  let c = C(n: 1) as dyn Concurrent
  io.print(\"x\")
";
    assert_eq!(
        errors(&yn(src).1),
        [
            "E200 5:6 unresolved trait `Drop`",
            "E333 8:11 `dyn Rand` is not object-safe: `Rand.choice` is generic",
            "E017 9:11 the std handler type `Sched` as `dyn Sched`: a call on it does not reach \
             the handler's operations yet (#2691 item 1)",
        ]
    );
}

#[test]
fn a_marker_impl_in_yan_is_its_header_alone() {
    // A trait or impl with no members has no indented block (R1003, #2691 item 4).
    let src = "trait Marked

type Coop = { n: int }

impl Sched for Coop
  width(self) -> int = 1

impl Concurrent for Coop

impl Marked for Coop

marked[T: Marked](x: T) -> int = 1

main() uses io =
  with sched = Coop(n: 2)
    par concurrent
      io.print(\"a\")
      io.print(\"b\")
  io.print(\"\\(marked(Coop(n: 1)))\")
";
    assert_eq!(run(src), (Vec::new(), "a\nb\n1\n".to_owned()));
}

#[test]
fn the_module_declares_each_std_trait_it_names_for_the_checker() {
    // #2770 item 4: the module's Yan Core carries `Exit` and `Fs` as the std sources declare
    // them, marked `@std`, so yan-check types a call through a bound on either; raise leaves
    // the declarations out.
    let src = "status[T: Exit](e: T) -> u8 = e.code()\n\nreads[T: Fs](f: T, p: str) -> str fail FsError = f.read(p)?\n";
    let (m, d) = yn(src);
    let m = m.unwrap_or_else(|| panic!("{:#?}", errors(&d)));
    let text = yan_core::print(&m);
    assert!(
        text.contains("@std\npub trait Exit {\n    fn code(let self: Self) -> u8\n}"),
        "{text}"
    );
    assert!(
        text.contains("    fn read(let self: Self, let path: Str) -> Str fail FsError\n"),
        "{text}"
    );
    assert!(errors(&yan_check::check("t.yn", src, &m)).is_empty());
    // The checker reads the signatures: a wrong binding of `Exit.code` is E201 (R1216).
    let bad = text.replace("let _t1: u8 = Exit.code", "let _t1: Str = Exit.code");
    let (b, pd) = yan_core::parse("t.yir", &bad);
    assert!(pd.is_empty(), "{pd:?}");
    let codes: Vec<String> = yan_check::check("t.yir", &bad, &b.expect("parses"))
        .into_iter()
        .map(|d| d.code)
        .collect();
    assert!(codes.contains(&"E201".to_owned()), "{codes:?}\n{bad}");
    let raised =
        yan_hir::raise::raise(&m, &yan_surface::TriviaTable::default(), &StdInfo).expect("raises");
    assert!(
        !raised
            .module
            .items
            .iter()
            .any(|it| matches!(&it.kind, j::ItemKind::Trait(_))),
        "{:?}",
        raised.module.items
    );
}

#[test]
fn a_module_that_names_any_std_trait_declares_it() {
    // #2782 item 3: every trait of the std sources can be declared, `Time` with the failures of
    // `std.error` its signatures name, so a call through a bound on any of them is typed by
    // yan-check. A trait that could not be declared would leave such calls E017 (R1351).
    for tr in yan_std::registry::TRAITS {
        let src = format!("def f[T: {tr}](t: T) -> int:\n    return 0\n");
        let (m, d) = yan_yag::parse("t.yag", &src, false);
        assert!(d.is_empty(), "{d:?}");
        let (m, d) =
            elaborate("t.yag", &src, &m.expect("parses"), Options::default()).expect("supported");
        assert!(errors(&d).is_empty(), "{tr}: {:?}", errors(&d));
        let declared = m.items.iter().any(|it| {
            matches!(&it.kind, y::ItemKind::Trait(t) if t.path == [tr])
                && yan_core::trait_call::is_std_declaration(it)
        });
        assert!(declared, "{tr}\n{}", yan_core::print(&m));
        assert!(
            std_traits::check_declarations("t.yir", &m).is_empty(),
            "{tr}"
        );
    }
}

#[test]
fn a_call_through_a_bound_on_time_is_typed_by_the_checker() {
    // #2782 item 3: `Time` is declared, so binding `Time.now` at the wrong type is E201.
    let src = "stamp[T: Time](t: T) -> Instant = t.now()\n";
    let (m, d) = yn(src);
    let m = m.unwrap_or_else(|| panic!("{:#?}", errors(&d)));
    let text = yan_core::print(&m);
    assert!(text.contains("@std\npub trait Time {\n"), "{text}");
    assert!(text.contains("pub record Timeout {}"), "{text}");
    let bad = text.replace("let _t1: Instant = Time.now", "let _t1: Str = Time.now");
    let (b, pd) = yan_core::parse("t.yir", &bad);
    assert!(pd.is_empty(), "{pd:?}");
    let codes: Vec<String> = yan_check::check("t.yir", &bad, &b.expect("parses"))
        .into_iter()
        .map(|d| d.code)
        .collect();
    // At the binding, and at the `ret` of a `Str` where `Instant` is returned.
    assert_eq!(codes, ["E201", "E201"], "{bad}");
}

#[test]
fn a_hand_written_std_declaration_is_the_std_sources() {
    // #2782 item 2: a `@std` declaration other than the std sources' is E146, at the item.
    let check = |body: &str| -> Vec<String> {
        let src = format!("module t\n\n{body}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        std_traits::check_declarations("t.yir", &m.expect("parses"))
            .into_iter()
            .map(|d| format!("{} {}:{} {}", d.code, d.span.line, d.span.col, d.message))
            .collect()
    };
    let exit = "@std\npub trait Exit {\n    fn code(let self: Self) -> u8\n}\n";
    assert!(check(exit).is_empty(), "{:?}", check(exit));
    let wrong = check(&exit.replace("-> u8", "-> Str"));
    assert_eq!(wrong.len(), 1, "{wrong:?}");
    assert!(wrong[0].starts_with("E146 3:1 "), "{wrong:?}");
    assert!(
        wrong[0].contains("`fn code(let self: Self) -> u8`"),
        "{wrong:?}"
    );
    let short = check("@std\npub trait Sched {\n}\n");
    assert!(
        short[0].contains("lacks `fn width(let self: Self) -> i64`"),
        "{short:?}"
    );
    // A trait of the module's own is not compared.
    assert!(check("pub trait Exit {\n    fn code(let self: Self) -> Str\n}\n").is_empty());
}

#[test]
fn env_and_proc_bindings_require_capability_handlers() {
    let src = "type Ordinary = { n: int }

main() =
  with env = Ordinary(n: 0)
    return
  with proc = Ordinary(n: 0)
    return
";
    assert_eq!(
        errors(&yn(src).1),
        [
            "E201 4:14 expected `Env`, found `Ordinary`",
            "E201 6:15 expected `Proc`, found `Ordinary`",
        ]
    );
}
