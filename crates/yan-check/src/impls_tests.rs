//! An impl against its trait in Yan Core as in the surfaces (#4589): each method has the
//! trait's signature with the for-type for `Self`, the impl's associated types for `Self.A` and
//! the impl's trait arguments for the trait's parameters (R1216, R1245), a method's own type
//! parameters compared by position with their bounds; each method without a default and each
//! associated type is defined once, with nothing the trait does not declare (R1216); a breach is
//! E298 at the method or the impl. An impl's `unsafe` is its trait's (R1288, E920), and two impls
//! of a trait whose for-types and arguments unify are E220 at the second (R1229).

use crate::check;

/// A diagnostic as these tests read it: `(code, line, column, message, labels)`.
type Found = (String, u32, u32, String, Vec<(u32, u32)>);

/// Each diagnostic of `codes` in `src`.
fn diags(src: &str, codes: &[&str]) -> Vec<Found> {
    let (m, d) = yan_core::parse("t.yir", src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    (check("t.yir", src, &m.unwrap()).into_iter())
        .filter(|d| codes.contains(&d.code.as_str()))
        .map(|d| {
            let labels = d.labels.iter().map(|l| (l.span.line, l.span.col)).collect();
            (d.code, d.span.line, d.span.col, d.message, labels)
        })
        .collect()
}

/// `(line, column, message)` of each E298, E220 and E920 in `src`.
fn found(src: &str) -> Vec<(u32, u32, String)> {
    (diags(src, &["E298", "E220", "E920"]).into_iter())
        .map(|(c, l, k, m, _)| (l, k, format!("{c} {m}")))
        .collect()
}

const TRAIT: &str = "module t
record P { x: i64 }
record Q { x: i64 }
record Bad { msg: Str }
trait Tr {
    fn a(let self: Self) -> i64
    fn b(let self: Self, let n: i64) -> i64 fail Bad
    fn c(cap io: Io, let self: Self) -> i64
    fn d(let self: Self) -> i64 {
        ret 7
    }
}
";

/// An impl of `Tr` for `P` with `fns`, after `TRAIT` (which ends on line 12).
fn of_tr(fns: &str) -> String {
    format!("{TRAIT}impl Tr for P {{\n{fns}}}\n")
}

const A: &str = "    fn a(let self: P) -> i64 {\n        ret 1\n    }\n";
const B: &str = "    fn b(let self: P, let n: i64) -> i64 fail Bad {\n        ret n\n    }\n";
const C: &str = "    fn c(cap io: Io, let self: P) -> i64 {\n        ret 2\n    }\n";

fn sig_differs(name: &str) -> String {
    format!("E298 `{name}` does not have the signature `Tr` declares for it")
}

#[test]
fn a_matching_impl_that_leaves_a_default_out_is_clean() {
    assert_eq!(found(&of_tr(&format!("{A}{B}{C}"))), []);
    // `Self` may be written for the for-type, and a default may be defined.
    let d = "    fn d(let self: Self) -> i64 {\n        ret 8\n    }\n";
    let a = A.replace("self: P", "self: Self");
    assert_eq!(found(&of_tr(&format!("{a}{B}{C}{d}"))), []);
}

#[test]
fn each_way_a_signature_can_differ_is_e298_at_the_method() {
    let cases = [
        // Arity, a parameter's convention, type and name, the result.
        A.replace("let self: P)", "let self: P, let extra: i64)"),
        B.replace("let n: i64", "inout n: i64"),
        B.replace("let n: i64", "let n: bool"),
        B.replace("let n: i64", "let m: i64")
            .replace("ret n", "ret m"),
        A.replace("-> i64", "-> Str").replace("ret 1", "ret \"s\""),
        // The failure, and the `uses` clause as a `cap` parameter.
        B.replace(" fail Bad", ""),
        C.replace("cap io: Io, ", ""),
        // A method's own type parameters.
        A.replace("fn a(", "fn a[T: Type]("),
    ];
    let name = |f: &str| f.trim_start().trim_start_matches("fn ")[..1].to_owned();
    for f in cases {
        let n = name(&f);
        let others = [("a", A), ("b", B), ("c", C)]
            .into_iter()
            .filter(|(m, _)| *m != n)
            .map(|(_, d)| d);
        let fns: String = std::iter::once(f.as_str()).chain(others).collect();
        let ds = diags(&of_tr(&fns), &["E298"]);
        let line = 14
            + fns
                .lines()
                .position(|l| l.contains(&format!("fn {n}")))
                .unwrap();
        let declared = 6 + ["a", "b", "c"].iter().position(|m| *m == n).unwrap();
        let want = (
            "E298".to_owned(),
            line as u32,
            8,
            sig_differs(&n)[5..].to_owned(),
            vec![(declared as u32, 8)],
        );
        assert_eq!(ds, [want], "{f}");
    }
}

#[test]
fn a_missing_a_repeated_and_a_foreign_method_are_e298() {
    // `b` and `c` missing: once, at the impl, naming both; the default `d` is not missing.
    assert_eq!(
        found(&of_tr(A)),
        [(
            13,
            1,
            "E298 the impl of `Tr` does not define method `b`, method `c`".to_owned()
        )]
    );
    let extra = "    fn e(let self: P) -> i64 {\n        ret 3\n    }\n";
    let ds = diags(&of_tr(&format!("{A}{A}{B}{C}{extra}")), &["E298"]);
    let msgs: Vec<_> = ds
        .iter()
        .map(|(_, l, k, m, ls)| (*l, *k, m.as_str(), ls.clone()))
        .collect();
    assert_eq!(
        msgs,
        [
            (17, 8, "`a` is defined a second time", vec![(14, 8)]),
            (26, 8, "`e` is not a method of `Tr`", vec![]),
        ]
    );
    // A method beside the trait's is E298 once, whatever its `unsafe` (R1289).
    let extra = extra.replace("    fn e", "    unsafe fn e");
    let ds = found(&of_tr(&format!("{A}{B}{C}{extra}")));
    assert_eq!(
        ds,
        [(23, 15, "E298 `e` is not a method of `Tr`".to_owned())]
    );
}

const AREA: &str = "module t
record P { x: i64 }
record Bad { msg: Str }
trait Area {
    type Out
    type Err
    fn area(let self: Self) -> Self.Out
    fn check(let self: Self, let n: i64) -> i64 fail Self.Err
}
";

#[test]
fn associated_types_are_substituted_and_fixed_once() {
    let fns = "    fn area(let self: P) -> f64 {
        ret 1.0
    }
    fn check(let self: Self, let n: i64) -> i64 fail Self.Err {
        ret n
    }
}
";
    let impl_ = |types: &str| format!("{AREA}impl Area for P {{\n{types}{fns}");
    let both = "    type Out = f64\n    type Err = Bad\n";
    assert_eq!(found(&impl_(both)), []);
    // `Self.Out` is `i64` here, so `area`'s `f64` is not the trait's.
    let ds = found(&impl_("    type Out = i64\n    type Err = Bad\n"));
    assert_eq!(ds, [(13, 8, sig_differs("area").replace("Tr", "Area"))]);
    let ds = found(&impl_("    type Out = f64\n"));
    let missing = "E298 the impl of `Area` does not define type `Err`";
    assert!(ds.contains(&(10, 1, missing.to_owned())), "{ds:?}");
    let ds = found(&impl_(&format!(
        "{both}    type Out = f64\n    type More = i64\n"
    )));
    assert_eq!(
        ds,
        [
            (
                10,
                1,
                "E298 the associated type `Out` is defined a second time".to_owned()
            ),
            (
                10,
                1,
                "E298 `More` is not an associated type of `Area`".to_owned()
            ),
        ]
    );
}

#[test]
fn a_generic_trait_and_a_generic_method_compare_after_substitution() {
    let src = "module t
record P { x: i64 }
record Box[T: Type] { v: T }
trait Conv[A: Type] {
    fn conv(let self: Self) -> A
}
trait Pick {
    fn pick[T: Type is Eq](let self: Self, let xs: List[T]) -> T
}
impl Conv[i64] for P {
    fn conv(let self: P) -> i64 {
        ret 1
    }
}
impl[T: Type] Conv[T] for Box[T] {
    fn conv(let self: Box[T]) -> T {
        let v: T = copy self.v
        ret v
    }
}
impl Pick for P {
    fn pick[U: Type is Eq](let self: P, let xs: List[U]) -> U {
        let v: U = std.list.get[U](let xs, let 0)
        ret v
    }
}
";
    assert_eq!(found(src), []);
    // The trait argument is the result; another type is not.
    let wrong = src.replace(
        "fn conv(let self: P) -> i64 {\n        ret 1",
        "fn conv(let self: P) -> Str {\n        ret \"s\"",
    );
    assert_eq!(
        found(&wrong),
        [(11, 8, sig_differs("conv").replace("Tr", "Conv"))]
    );
    // A method's own type parameter keeps its bound.
    let wrong = src.replace("fn pick[U: Type is Eq]", "fn pick[U: Type]");
    assert_eq!(
        found(&wrong),
        [(22, 8, sig_differs("pick").replace("Tr", "Pick"))]
    );
}

#[test]
fn an_impl_keeps_its_traits_unsafe() {
    let src = "module t
record P { x: i64 }
unsafe trait Sealed {
    fn tag(let self: Self) -> i64
}
trait Plain {
    fn tag(let self: Self) -> i64
}
impl Sealed for P {
    fn tag(let self: P) -> i64 {
        ret 1
    }
}
unsafe impl Plain for P {
    fn tag(let self: P) -> i64 {
        ret 2
    }
}
";
    assert_eq!(
        found(src),
        [
            (
                9,
                1,
                "E920 `Sealed` is an unsafe trait, so its impl is written `unsafe impl`".to_owned()
            ),
            (
                14,
                1,
                "E920 `Plain` is not an unsafe trait, so its impl is not `unsafe`".to_owned()
            ),
        ]
    );
    let fixed = src
        .replace("impl Sealed", "unsafe impl Sealed")
        .replace("unsafe impl Plain", "impl Plain");
    assert_eq!(found(&fixed), []);
}

#[test]
fn overlapping_impls_are_e220_at_the_second() {
    let src = |heads: [&str; 2]| {
        let mut s = "module t
record P { x: i64 }
record K[A: Type, V: Type] { a: A, v: V }
trait Tr {
    fn a(let self: Self) -> i64
}
"
        .to_owned();
        for h in heads {
            let for_ty = h.rsplit(" for ").next().unwrap();
            s += &format!(
                "{h} {{\n    fn a(let self: {for_ty}) -> i64 {{\n        ret 1\n    }}\n}}\n"
            );
        }
        s
    };
    let ds = diags(&src(["impl Tr for P", "impl Tr for P"]), &["E220"]);
    let want = (
        "E220".to_owned(),
        12,
        1,
        "`P` already implements `Tr`".to_owned(),
        vec![(7, 1)],
    );
    assert_eq!(ds, [want]);
    let ds = found(&src([
        "impl Tr for K[i64, i64]",
        "impl[V: Type] Tr for K[i64, V]",
    ]));
    let msg = "E220 this impl of `Tr` for `K[i64, V]` overlaps an earlier one";
    assert_eq!(ds, [(12, 1, msg.to_owned())]);
    let ds = found(&src([
        "impl[A: Type] Tr for K[A, i64]",
        "impl[V: Type] Tr for K[i64, V]",
    ]));
    assert_eq!(ds.len(), 1, "{ds:?}");
    // Heads that do not unify, and one parameter at two places, do not overlap.
    assert_eq!(
        found(&src([
            "impl[V: Type] Tr for K[i64, V]",
            "impl[U: Type] Tr for K[Str, U]"
        ])),
        []
    );
    assert_eq!(
        found(&src([
            "impl[A: Type] Tr for K[A, A]",
            "impl Tr for K[i64, Str]"
        ])),
        []
    );
}

#[test]
fn trait_arguments_take_part_in_the_overlap() {
    let src = "module t
record P { x: i64 }
trait Conv[A: Type] {
    fn conv(let self: Self) -> A
}
impl Conv[i64] for P {
    fn conv(let self: P) -> i64 {
        ret 1
    }
}
impl Conv[Str] for P {
    fn conv(let self: P) -> Str {
        ret \"s\"
    }
}
";
    assert_eq!(found(src), []);
    let twice = src.replace(
        "Conv[Str] for P {\n    fn conv(let self: P) -> Str {\n        ret \"s\"",
        "Conv[i64] for P {\n    fn conv(let self: P) -> i64 {\n        ret 2",
    );
    assert_eq!(
        found(&twice),
        [(11, 1, "E220 `P` already implements `Conv`".to_owned())]
    );
}

/// A claim of an auto trait asks a parameter `Send`, `Sync` and what the type's declaration asks of
/// it, at its arguments (R1606); any other bound is E924.
#[test]
fn a_claim_asks_what_its_type_asks() {
    let src = "module t

trait Plain {
}

trait At[I: Type] {
}

record Table[K: Type is Plain, V: Type is At[K]] { k: K, p: Ptr[V] }

unsafe impl[A: Type is Plain + Send, B: Type is At[A] + Send] Send for Table[A, B] {
}

unsafe impl[A: Type is Plain, B: Type is At[i64]] Sync for Table[A, B] {
}

record Cellar[T: Type] { p: Ptr[T] }

unsafe impl[T: Type is Sync] Send for Cellar[T] {
}

unsafe impl[T: Type is Plain] Sync for Cellar[T] {
}
";
    let got: Vec<_> = (diags(src, &["E924"]).into_iter())
        .map(|(_, l, _, m, _)| (l, m.contains("At[i64]")))
        .collect();
    assert_eq!(got, [(14, true), (22, false)]);
}
