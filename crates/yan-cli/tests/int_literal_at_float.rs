//! An integer literal written where a binary float type is declared is that float (3.4, R656):
//! the interpreter and `--opt` kept it a `Value::Int`, so `show[f64]` of `let n: f64 = 1` printed
//! `1` and an equality with `1.0` failed, where native code prints `1.0` (#4557). Each site a
//! literal takes its type at: a `let`, an assignment, an argument, a `ret`, a record field, a
//! sum variant's field, a tuple part, a `std` parameter at `T = f64`, a generic instance, a
//! constant, a negative and a hex literal; a field of a generic constructor at the declared
//! type's arguments, a `jump` and a `become` argument, a closure's argument and `ret`, and a
//! method's argument through its trait and its type.

mod common;

use std::process::Command;

const REPRO: &str = r#"module h

fn pick(let v: f64) -> i64 {
    let one: f64 = 1.0
    let same: bool = std.cmp.eq[f64](let v, let one)
    if same { ret 1 } else { ret 2 }
}

fn main(cap io: Io) -> Unit {
    let n: f64 = 1
    let r: i64 = pick(let n)
    let t: Str = std.fmt.show[i64](let r)
    std.io.print(cap io, let t)
    let u: Str = std.fmt.show[f64](let n)
    std.io.print(cap io, let u)
    ret ()
}
"#;

const SITES: &str = r#"module h

record P { x: f64, n: i64 }

sum S { A { v: f64 }, B }

const K: f64 = 2

const H: f64 = 0x10

fn id[T: Type](let v: T) -> T {
    ret v
}

fn half(let v: f64) -> f64 {
    let two: f64 = 2.0
    let h: f64 = div_f64(let v, let two)
    ret h
}

fn three() -> f64 {
    ret 3
}

fn show(cap io: Io, let v: f64) -> Unit {
    let s: Str = std.fmt.show[f64](let v)
    std.io.print(cap io, let s)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let a: f64 = 1
    show(cap io, let a)
    var b: f64 = 0.5
    b = 4
    show(cap io, let b)
    let c: f64 = half(let 5)
    show(cap io, let c)
    let d: f64 = three()
    show(cap io, let d)
    let p: P = P { x: 6, n: 6 }
    let px: f64 = p.x
    show(cap io, let px)
    let t: Tuple(f64, i64) = (7, 7)
    let ts: Str = std.fmt.show[Tuple(f64, i64)](let t)
    std.io.print(cap io, let ts)
    var xs: List[f64] = std.list.new[f64]()
    std.list.append[f64](inout xs, sink 8)
    let xss: Str = std.fmt.show[List[f64]](let xs)
    std.io.print(cap io, let xss)
    let g: f64 = id[f64](let 9)
    show(cap io, let g)
    show(cap io, let K)
    show(cap io, let H)
    let m: f64 = -10
    show(cap io, let m)
    let sv: S = A { v: 11 }
    match sv {
        A { v: w } => { show(cap io, let w) }
        B => { ret () }
    }
    ret ()
}
"#;

const MORE: &str = r#"module h

record Bx[T: Type] { v: T }

record P { v: f64 }

trait Scale {
    fn scale(let self: Self, let k: f64) -> f64
}

impl Scale for P {
    fn scale(let self: P, let k: f64) -> f64 {
        let a: f64 = self.v
        let r: f64 = mul_f64(let a, let k)
        ret r
    }
}

fn g(let a: f64) -> f64 {
    ret a
}

fn tail(let a: f64) -> f64 {
    become g(let 5)
}

fn joined(let b: bool) -> f64 {
    jp k(let a: f64) { ret a }
    if b { jump k(6) } else { jump k(0.5) }
}

fn apply(let f: Fn(let f64) -> f64) -> f64 {
    let y: f64 = f(let 9)
    ret y
}

fn show(cap io: Io, let v: f64) -> Unit {
    let s: Str = std.fmt.show[f64](let v)
    std.io.print(cap io, let s)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let o: Option[f64] = Some { value: 1 }
    let os: Str = std.fmt.show[Option[f64]](let o)
    std.io.print(cap io, let os)
    var q: Option[f64] = None
    q = Some { value: 2 }
    let qs: Str = std.fmt.show[Option[f64]](let q)
    std.io.print(cap io, let qs)
    let b: Bx[f64] = Bx[f64] { v: 3 }
    let bv: f64 = b.v
    show(cap io, let bv)
    let c: Bx[f64] = Bx { v: 4 }
    let cv: f64 = c.v
    show(cap io, let cv)
    let z: f64 = 0.0
    let t: f64 = tail(let z)
    show(cap io, let t)
    let yes: bool = true
    let j: f64 = joined(let yes)
    show(cap io, let j)
    let f: Fn(let f64) -> f64 = fn [](let x: f64) -> f64 { ret x }
    let l: f64 = f(let 7)
    show(cap io, let l)
    let h: Fn() -> f64 = fn []() -> f64 { ret 8 }
    let hv: f64 = h()
    show(cap io, let hv)
    let id: Fn(let f64) -> f64 = fn [](let x: f64) -> f64 { ret x }
    let a: f64 = apply(let id)
    show(cap io, let a)
    let d: P = P { v: 1.5 }
    let m: f64 = Scale.scale(let d, let 2)
    show(cap io, let m)
    let e: P = P { v: 1.5 }
    let n: f64 = P.scale(let e, let 4)
    show(cap io, let n)
    ret ()
}
"#;

/// Constants of a list, a tuple and a record: native code does not take these forms yet
/// (E017), so the interpreter and `--opt` only.
const CONSTS: &str = r#"module h

record P { x: f64 }

const XS: List[f64] = [1, 2]

const T: Tuple(f64, i64) = (3, 3)

const R: P = P { x: 4 }

fn main(cap io: Io) -> Unit {
    let a: Str = std.fmt.show[List[f64]](let XS)
    std.io.print(cap io, let a)
    let b: Str = std.fmt.show[Tuple(f64, i64)](let T)
    std.io.print(cap io, let b)
    let r: P = R
    let rx: f64 = r.x
    let c: Str = std.fmt.show[f64](let rx)
    std.io.print(cap io, let c)
    ret ()
}
"#;

/// A literal operand of a scalar `<op>_f64`, which elaboration writes as `2.0` itself: native
/// code reads such an operand's integer bits as the float (a separate gap), so the interpreter
/// and `--opt` only.
const OPERANDS: &str = r#"module h

fn main(cap io: Io) -> Unit {
    let x: f64 = 5.0
    let h: f64 = div_f64(let x, let 2)
    let a: f64 = add_f64(let 1, let h)
    let s: Str = std.fmt.show[f64](let a)
    std.io.print(cap io, let s)
    ret ()
}
"#;

const ENGINES: [&[&str]; 5] = [
    &["--backend", "interp"],
    &["--opt"],
    &["--ub"],
    &["--backend", "machine"],
    &["--backend", "cranelift"],
];

/// Checks `src` strictly, then runs it on each of `engines` and expects `want` on each.
fn on_engines(name: &str, src: &str, engines: &[&[&str]], want: &str) {
    let dir = common::TempDir::new(&format!("yan-int-literal-at-float-{name}"));
    let file = dir.join("m.yir");
    std::fs::write(&file, src).unwrap();
    let check = Command::new(common::yan())
        .args(["check", "--strict"])
        .arg(&file)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&check.stdout);
    assert!(check.status.success(), "check: {text}");
    for flags in engines {
        let out = Command::new(common::yan())
            .arg("run")
            .args(*flags)
            .arg(&file)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {err}");
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            want,
            "{flags:?}: {err}"
        );
    }
}

#[test]
fn an_int_literal_bound_at_f64_is_a_float() {
    on_engines("repro", REPRO, &ENGINES, "1\n1.0\n");
}

#[test]
fn an_int_literal_at_f64_is_a_float_at_every_site() {
    let want = "1.0\n4.0\n2.5\n3.0\n6.0\n(7.0, 7)\n[8.0]\n9.0\n2.0\n16.0\n-10.0\n11.0\n";
    on_engines("sites", SITES, &ENGINES, want);
}

#[test]
fn an_int_literal_at_f64_is_a_float_through_constructors_jumps_closures_and_methods() {
    let want = "1.0\n2.0\n3.0\n4.0\n5.0\n6.0\n7.0\n8.0\n9.0\n3.0\n6.0\n";
    on_engines("more", MORE, &ENGINES, want);
}

#[test]
fn an_int_literal_in_an_f64_constant_is_a_float() {
    let engines: [&[&str]; 2] = [&["--backend", "interp"], &["--opt"]];
    on_engines("consts", CONSTS, &engines, "[1.0, 2.0]\n(3.0, 3)\n4.0\n");
}

#[test]
fn an_int_literal_operand_of_an_f64_op_is_a_float() {
    let engines: [&[&str]; 2] = [&["--backend", "interp"], &["--opt"]];
    on_engines("operands", OPERANDS, &engines, "3.5\n");
}
