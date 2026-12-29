//! A `cap` argument is written at a capability parameter only (#4578): at a value parameter it
//! is the convention mismatch of R1478 and R1479, E404 where the parameter is `inout` and E427
//! where it is `let` or `sink`, at every call kind whose parameters line up with its arguments: a
//! module function, a generic one, a method, a call through a bound, a `become`, a function
//! value, an intrinsic, a std function and a capability operation past its receiver. A
//! capability passed where the callee takes one, a std function's capability-typed parameter
//! (`std.cluster.group`) among them, stays clean, and a `cap` receiver of a std trait's
//! function is one diagnostic.

use crate::check;

const ITEMS: &str = "record W { n: u8 }

trait Name {
    fn name(let self: Self, let k: u8) -> u8
}

impl Name for W {
    fn name(let self: Self, let k: u8) -> u8 {
        ret k
    }
}

fn f(let x: u8, let y: u8) -> u8 {
    ret x
}

fn g[T: Type](let x: T, let y: u8) -> u8 {
    ret y
}

fn eat(sink x: u8) -> u8 {
    ret x
}

fn bump(inout x: u8) -> Unit {
    ret ()
}

fn k(cap io: Io, let y: u8) -> u8 {
    ret y
}
";

/// `(code, line)` of each error of the module made of [`ITEMS`] and `rest`, which starts at
/// line [`first`].
fn errors(rest: &str) -> Vec<(String, u32)> {
    let src = format!("module t\n{ITEMS}{rest}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line))
        .collect()
}

/// The line `rest` starts at: after the module line and [`ITEMS`].
fn first() -> u32 {
    u32::try_from(ITEMS.lines().count()).unwrap() + 2
}

#[test]
fn a_cap_argument_at_a_value_parameter_is_a_convention_mismatch() {
    let rest = "fn main(cap io: Io) -> Unit {
    let a: u8 = f(cap io, let 1)
    let b: u8 = g[u8](cap io, let 1)
    let c: u8 = eat(cap io)
    bump(cap io)
    let w: W = W { n: 1 }
    let e: u8 = W.name(let w, cap io)
    let h: Fn(let u8, let u8) -> u8 = f
    let i: u8 = h(cap io, let 1)
    let j: u8 = add_checked_u8(cap io, let 1)
    let t: Str = std.fmt.show[u8](cap io)
    ret ()
}
";
    let l = first();
    let want: Vec<(String, u32)> = [
        ("E427", 1),
        ("E427", 2),
        ("E427", 3),
        ("E404", 4),
        ("E427", 6),
        ("E427", 8),
        ("E427", 9),
        ("E427", 10),
    ]
    .into_iter()
    .map(|(c, k)| (c.to_owned(), l + k))
    .collect();
    assert_eq!(errors(rest), want);
}

#[test]
fn a_cap_argument_past_a_capability_receiver_bound_or_become() {
    let rest = "fn through[T: Type is Name](cap io: Io, let t: T) -> u8 {
    let r: u8 = Name.name(let t, cap io)
    ret r
}

fn tail(cap io: Io, let a: u8, let b: u8) -> u8 {
    become tail(cap io, cap io, let b)
}

fn main(cap io: Io) -> Unit {
    std.io.print(cap io, cap io)
    ret ()
}
";
    let l = first();
    let want: Vec<(String, u32)> = [("E427", 1), ("E427", 6), ("E427", 10)]
        .into_iter()
        .map(|(c, k)| (c.to_owned(), l + k))
        .collect();
    assert_eq!(errors(rest), want);
}

#[test]
fn well_moded_calls_stay_clean() {
    let rest = "fn through[T: Type is Name](cap io: Io, let t: T) -> u8 {
    let r: u8 = Name.name(let t, let 1)
    ret r
}

fn tail(cap io: Io, let a: u8, let b: u8) -> u8 {
    become tail(cap io, let a, let b)
}

fn main(cap io: Io, cap cluster: Cluster) -> Unit {
    let a: u8 = f(let 1, let 2)
    let b: u8 = g[u8](let 1, let 2)
    let c: u8 = eat(sink a)
    var d: u8 = 0
    bump(inout d)
    let w: W = W { n: 1 }
    let e: u8 = W.name(let w, let 1)
    let h: Fn(let u8, let u8) -> u8 = f
    let i: u8 = h(let 1, let 2)
    let j: u8 = add_checked_u8(let i, let 1)
    let m: u8 = k(cap io, let j)
    let t: Str = std.fmt.show[u8](let m)
    std.io.print(cap io, let t)
    let gr: Group[u8] = std.cluster.group[u8](cap cluster, let \"w\")
    ret ()
}
";
    assert_eq!(errors(rest), []);
}

/// A receiver passed `cap` to a std trait's function resolves through no bound: the mismatch is
/// the call's one diagnostic, not a function the call cannot find too (R291).
#[test]
fn a_cap_receiver_of_a_std_trait_function_is_one_diagnostic() {
    let rest = "@std
pub trait Exit {
    fn code(let self: Self) -> u8
}

fn a[T: Type is Exit](cap io: Io, let e: T) -> u8 {
    let s: u8 = Exit.code(cap io)
    let t: u8 = Exit.code(let e)
    ret t
}
";
    assert_eq!(errors(rest), [("E427".to_owned(), first() + 6)]);
}
