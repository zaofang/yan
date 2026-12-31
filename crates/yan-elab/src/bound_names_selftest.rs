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

#[test]
fn a_bound_on_a_std_trait_is_checked_like_any_other() {
    let src = "type H = { v: int }

impl Drop for H
  drop(var self) = ()

type Coop = { n: int }

impl Sched for Coop
  width(self) -> int = 1

impl Concurrent for Coop
  ok(self) -> int = 1

dropping[T: Drop](x: T) -> T = x

sending[T: Send](x: T) -> T = x

sharing[T: Sync](x: T) -> T = x

handler[T: Sched](x: T) -> T = x

marked[T: Concurrent](x: T) -> T = x

exiting[T: Exit + Nope](x: T) -> T = x

type Kept[T: Drop] = { item: T }

main() uses io =
  let h = dropping(H(v: 1))
  let n = sending([1, 2])
  let s = sharing(\"a\")
  let c = handler(Coop(n: 1))
  let q = handler(sequential())
  let m = marked(Coop(n: 2))
  io.print(\"\\(h.v) \\(n.len()) \\(s) \\(c.n) \\(m.n)\")

unmet(r: Rc[int], k: Cell[int]) =
  let a = dropping(3)
  let b = sending(r)
  let c = sharing(k)
  let d = marked(sequential())
  let e = marked(5)
";
    assert_eq!(
        errors(&yn(src)),
        [
            // `Concurrent` is a marker: its impl defines nothing (R1216, #2668).
            "E298 12:3 `ok` is not a method of `Concurrent`",
            "E200 24:1 unresolved trait `Nope`",
            "E221 38:20 `int` does not implement `Drop`",
            "E221 39:19 `Rc[int]` does not implement `Send`",
            "E221 40:19 `Cell[int]` does not implement `Sync`",
            "E221 41:18 `Sched` does not implement `Concurrent`",
            "E221 42:18 `int` does not implement `Concurrent`",
        ]
    );
}

#[test]
fn a_std_trait_bound_in_yan_agent_is_checked_like_any_other() {
    let src = "class H:\n    v: int\n\n\
               impl Drop for H:\n    def drop(self: Self) -> None:\n        pass\n\n\
               def dropping[T: Drop](x: T) -> T:\n    return x\n\n\
               def sending[T: Send + Sync](x: T) -> T:\n    return x\n\n\
               def lost[T: Gone](x: T) -> T:\n    return x\n\n\
               def main() uses io:\n    h = dropping(H(v=1))\n    n = sending(3)\n    \
               io.print(str(h.v + n))\n    io.print(str(dropping(4)))\n";
    assert_eq!(
        errors(&yag(src)),
        [
            "E200 14:5 unresolved trait `Gone`",
            "E221 21:27 `int` does not implement `Drop`",
        ]
    );
}

#[test]
fn a_std_trait_bound_takes_its_own_arguments() {
    // A std trait with no declaration to read a signature from (`Drop`) gives none: a call
    // through the bound is E017, not an unresolved name. One of the std sources gives its own
    // (#2668, `std_traits_selftest`), `Exit` among them (#2691 item 2).
    let src = "type C = { n: int }

impl Sched for C
  width(self) -> int = 1

wide[T: Sched](x: T) -> int = x.width()

status[T: Exit](x: T) -> u8 = x.code()

gone[T: Drop](var x: T) = x.drop()
";
    assert_eq!(
        errors(&yn(src)),
        ["E017 10:27 `drop` of std trait `Drop` through a bound on `T`"]
    );
    // `Drop` takes no type argument and `Index` one (E343, R1245).
    for (src, want) in [
        (
            "dr[T: Drop[int]](x: T) -> T = x\n",
            "`Drop` is given 1 type arguments; it takes 0",
        ),
        (
            "ix[T: Index](x: T) -> T = x\n",
            "`Index` is given 0 type arguments; it takes 1",
        ),
    ] {
        let (ast, d) = yan_yn::parse("t.yn", src);
        assert!(d.is_empty(), "{d:?}");
        let (h, _) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
        let opts = Options {
            yn: true,
            ..Options::default()
        };
        let e = elaborate("t.yn", src, &h, opts).expect_err("E343");
        assert_eq!((e.code, e.what.as_str()), (Some("E343"), want));
    }
    let src = "ix[T: Index[int]](x: T) -> T = x\n";
    assert_eq!(errors(&yn(src)), Vec::<String>::new());
}

#[test]
fn a_supertrait_may_be_a_std_trait() {
    let src = "trait Owned: Drop
  id(self) -> int

type H = { v: int }

type P = { v: int }

impl Drop for H
  drop(var self) = ()

impl Owned for H
  id(self) -> int = 1

impl Owned for P
  id(self) -> int = 2
";
    let got = errors(&yn(src));
    assert_eq!(got.len(), 1, "{got:#?}");
    assert!(got[0].starts_with("E296 14:1 "), "{got:#?}");
}

#[test]
fn a_type_parameter_named_like_a_module_type_is_e230() {
    let named = |p: &str| {
        format!(
            "class E:\n    x: int\n\nclass A:\n    y: int\n\ndef first[{p}](tag: {p}) -> {p}:\n    return tag\n"
        )
    };
    let e230 = |d: &[Diagnostic]| {
        errors(d)
            .into_iter()
            .filter(|e| e.starts_with("E230"))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        e230(&yag(&named("E"))),
        [
            "E230 7:5 type parameter `E` has the name of a type this module names, which would hide it; rename the parameter"
        ]
    );
    assert!(errors(&yag(&named("T"))).is_empty());
    let yn_src = "type E = { x: int }\n\nfirst[E](tag: E) -> E = tag\n";
    assert_eq!(e230(&yn(yn_src)).len(), 1, "{:?}", errors(&yn(yn_src)));
}

/// A type parameter of a std item is that parameter beside a type of its name (R1498, #4816).
#[test]
fn a_type_parameter_of_a_std_item_is_its_own_beside_a_module_type() {
    for name in ["T", "A", "K", "S"] {
        let src = format!(
            "type {name} = {{ n: int }}\n\nmain() uses io =\n  let ys = [3, 1]\n  let x = {name}(n: 4)\n  \
             with alloc = Global()\n    io.print(\"\\(sorted(ys)) \\(x.n)\")\n"
        );
        assert_eq!(errors(&yn(&src)), Vec::<String>::new(), "{src}");
    }
}

/// A field's type may be `dyn` of a trait of the module, declared before or after it (R1004, #4794).
#[test]
fn a_field_may_be_dyn_of_a_module_trait() {
    let src = "
type Wrap[A] = { d: dyn Probe, a: A }

type Shape = One(d: dyn Probe) | Two(ds: List[dyn Probe])

trait Probe
  look(self) -> bool

type Bad = { d: dyn Lost }
";
    assert_eq!(errors(&yn(src)), ["E200 9:1 unresolved trait `Lost`"]);
}
