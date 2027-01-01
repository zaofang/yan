//! A function value stands where a function type is expected only when its parameters take
//! what a call through that type passes, with the expected conventions, its result fits the
//! expected one (R815) and its failure is one the expected type admits (R1506): E201 otherwise,
//! wherever the value goes, a binding, an argument to a declared, std or function-value callee,
//! a `ret`, a call's result, a constructor's field or a join point (`fn_fits`, #4398). A
//! function value bound by a `match` arm in a closure's body is called as a `let` of it is. A
//! plain function where a `par` one is expected is E201 (R815, R1291), and a closure literal's
//! written `fail` is compared where the type has one (R1506, #4402).

use crate::check;

fn codes(src: &str) -> Vec<(String, u32)> {
    let src = format!("module t\n{src}");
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

fn at(code: &str, lines: &[u32]) -> Vec<(String, u32)> {
    lines.iter().map(|l| (code.to_owned(), *l)).collect()
}

const TAKE: &str = "fn take(let f: Fn(let i64) -> i64) -> i64 {
    let n: i64 = f(let 1)
    ret n
}
";

/// `TAKE`, then `run(let g: <g>)` with `body` from line 6.
fn with_g(g: &str, body: &str) -> String {
    format!("{TAKE}fn run(let g: {g}) -> i64 {{\n{body}}}\n")
}

#[test]
fn a_function_taking_another_type_is_not_one_taking_the_expected_type() {
    let passed = "    let n: i64 = take(let g)\n    ret n\n";
    assert_eq!(
        codes(&with_g("Fn(let Str) -> i64", passed)),
        at("E201", &[7])
    );
    // Another number of parameters, another convention, another result.
    assert_eq!(
        codes(&with_g("Fn(let i64, let i64) -> i64", passed)),
        at("E201", &[7])
    );
    assert_eq!(
        codes(&with_g("Fn(sink i64) -> i64", passed)),
        at("E201", &[7])
    );
    assert_eq!(
        codes(&with_g("Fn(let i64) -> Str", passed)),
        at("E201", &[7])
    );
    let bound = "    let f: Fn(let i64) -> i64 = g\n    let n: i64 = f(let 1)\n    ret n\n";
    assert_eq!(
        codes(&with_g("Fn(let Str) -> i64", bound)),
        at("E201", &[7])
    );
    // A module function named as a value, as in the issue.
    let module = "fn s(let x: Str) -> i64 {
    ret 0
}
fn run() -> i64 {
    let n: i64 = take(let s)
    ret n
}
";
    assert_eq!(codes(&format!("{TAKE}{module}")), at("E201", &[10]));
    let lit = "fn run() -> i64 {
    let f: Fn(let i64) -> i64 = fn [](let x: Str) -> i64 {
        ret 0
    }
    let n: i64 = f(let 1)
    ret n
}
";
    assert_eq!(codes(lit), at("E201", &[3]));
    // A value that is not a function at all.
    let scalar = "fn run(let g: i64) -> i64 {
    let f: Fn(let i64) -> i64 = g
    ret 0
}
";
    assert_eq!(codes(scalar), at("E201", &[3]));
}

#[test]
fn parameters_are_contravariant_and_results_covariant() {
    // A function that takes one that may use `io` takes a pure one too; one returning a pure
    // function stands where one returning an `io` one is expected.
    let src = "fn wide(let g: Fn(let Fn(let i64) -> i64) -> i64) -> i64 {
    ret 0
}
fn back(let m: Fn() -> Fn(let i64) -> i64 uses io) -> i64 {
    ret 0
}
fn run(cap io: Io, let g: Fn(let Fn(let i64) -> i64 uses io) -> i64, let m: Fn() -> Fn(let i64) -> i64) -> i64 {
    let a: i64 = wide(let g)
    let b: i64 = back(let m)
    ret a
}
";
    assert_eq!(codes(src), []);
    // Through a parameter or a result, another type does not fit.
    let deep = "fn wide(let g: Fn(let Fn(let i64) -> i64) -> i64) -> i64 {
    ret 0
}
fn run(let g: Fn(let Fn(let Str) -> i64) -> i64, let m: Fn() -> Fn(let Str) -> i64) -> i64 {
    let a: i64 = wide(let g)
    let f: Fn() -> Fn(let i64) -> i64 = m
    ret a
}
";
    assert_eq!(codes(deep), at("E201", &[6, 7]));
}

#[test]
fn a_failing_value_fits_only_a_type_that_admits_its_failure() {
    let src = "record Bad { code: i64 }
record Other { code: i64 }
fn none(let f: Fn(let i64) -> i64) -> i64 {
    ret 0
}
fn both(let f: Fn(let i64) -> i64 fail Bad | Other) -> i64 {
    ret 0
}
fn other(let f: Fn(let i64) -> i64 fail Other) -> i64 {
    ret 0
}
fn run(let g: Fn(let i64) -> i64 fail Bad, let p: Fn(let i64) -> i64) -> i64 {
    let a: i64 = none(let g)
    let b: i64 = other(let g)
    let c: i64 = both(let g)
    let d: i64 = both(let p)
    ret a
}
";
    assert_eq!(codes(src), at("E201", &[14, 15]));
}

#[test]
fn a_call_result_a_field_and_a_join_point_are_checked_too() {
    let result = "fn make(let h: Fn(let Str) -> i64) -> Fn(let Str) -> i64 {
    ret h
}
fn run(let h: Fn(let Str) -> i64) -> i64 {
    let g: Fn(let i64) -> i64 = make(let h)
    let n: i64 = g(let 1)
    ret n
}
";
    assert_eq!(codes(result), at("E201", &[6]));
    let uses = "fn make(let h: Fn(let Str) -> Unit uses io) -> Fn(let Str) -> Unit uses io {
    ret h
}
fn run(cap io: Io, let h: Fn(let Str) -> Unit uses io) -> Unit {
    let g: Fn(let Str) -> Unit = make(let h)
    ret ()
}
";
    assert_eq!(codes(uses), at("E201", &[6]));
    let field = "record Box { f: Fn(let i64) -> i64 }
fn run(cap io: Io, let h: Fn(let Str) -> i64, let p: Fn(let i64) -> i64, let k: Fn(let i64) -> i64 uses io) -> i64 {
    let a: Box = Box { f: h }
    let b: Box = Box { f: k }
    let c: Box = Box { f: p }
    let o: Option[Fn(let i64) -> i64] = Some { value: h }
    let q: Option[Fn(let i64) -> i64] = Some { value: p }
    ret 0
}
";
    assert_eq!(codes(field), at("E201", &[4, 5, 7]));
    let jp = "fn run(let h: Fn(let Str) -> i64) -> i64 {
    jp k(let f: Fn(let i64) -> i64) {
        let n: i64 = f(let 1)
        ret n
    }
    jump k(h)
}
";
    assert_eq!(codes(jp), at("E201", &[7]));
}

#[test]
fn a_function_value_call_takes_its_parameters_types() {
    let src = "fn run(let f: Fn(let i64) -> i64) -> i64 {
    let n: i64 = f(let \"x\")
    ret n
}
";
    assert_eq!(codes(src), at("E201", &[3]));
}

#[test]
fn a_generic_callee_compares_at_its_type_arguments() {
    let src = "fn apply[T: Type](let f: Fn(let T) -> T, let x: T) -> T {
    let y: T = f(let x)
    ret y
}
fn run(let p: Fn(let i64) -> i64, let s: Fn(let Str) -> i64) -> i64 {
    let a: i64 = apply[i64](let p, let 1)
    let b: i64 = apply[i64](let p, let 1)
    let c: i64 = apply[i64](let s, let 1)
    ret a
}
";
    assert_eq!(codes(src), at("E201", &[9]));
    // Without its type argument the call is E202, and `s` is compared at no instance (#4600).
    let src = src.replace("apply[i64](let s", "apply(let s");
    assert_eq!(codes(&src), at("E202", &[9]));
}

#[test]
fn a_std_callee_compares_a_function_type_argument() {
    let src = "fn run(let g: Fn(let Str) -> Unit, let p: Fn(let i64) -> Unit) -> Unit {
    var xs: List[Fn(let i64) -> Unit] = std.list.new[Fn(let i64) -> Unit]()
    std.list.append[Fn(let i64) -> Unit](inout xs, sink g)
    std.list.append[Fn(let i64) -> Unit](inout xs, sink p)
    ret ()
}
";
    assert_eq!(codes(src), at("E201", &[4]));
}

#[test]
fn a_match_arm_binder_in_a_closure_passes_what_its_type_names() {
    let src = "fn quiet(let f: Fn(let Str) -> Unit) -> Unit {
    let n: Unit = f(let \"x\")
    ret n
}
fn run(cap io: Io, let o: Option[Fn(let Str) -> Unit uses io]) -> Unit {
    let k: Fn(let Str) -> Unit = fn [let o](let s: Str) -> Unit {
        match o {
            Some { value: f } => {
                let u: Unit = f(let s)
            }
            None => {}
        }
        ret ()
    }
    let n: Unit = quiet(let k)
    ret n
}
";
    assert_eq!(codes(src), at("E301", &[16]));
    let pure = src.replace("Unit uses io]", "Unit]");
    assert_eq!(codes(&pure), []);
}

#[test]
fn a_method_compares_over_its_impl_and_trait_parameters_as_any_type() {
    let src = "record Cell[T: Type] { v: T }
trait Map[T: Type] {
    fn map(let self: Self, let f: Fn(let T) -> T) -> i64
}
impl[T: Type] Map[T] for Cell[T] {
    fn map(let self: Cell[T], let f: Fn(let T) -> T) -> i64 {
        ret 1
    }
}
fn run(let c: Cell[i64], let p: Fn(let i64) -> i64, let s: Fn(let i64, let i64) -> i64) -> i64 {
    let a: i64 = Cell.map(let c, let p)
    let b: i64 = Cell.map(let c, let s)
    ret a
}
";
    assert_eq!(codes(src), at("E201", &[13]));
}

#[test]
fn a_plain_function_does_not_stand_where_a_par_one_is_expected() {
    // `par` below plain (R815, R1291): a plain value bound, passed, returned or put in a field
    // at a `par` type is E201, and so is one reached through a parameter or the result; a
    // literal takes the binding's `par`, its captures checked where it goes (R1292).
    let src = "record Box { f: par Fn(let i64) -> i64 }
fn both(let f: par Fn(let i64) -> i64) -> i64 {
    ret 0
}
fn inc(let x: i64) -> i64 {
    ret x
}
fn back(let f: Fn(let i64) -> i64) -> par Fn(let i64) -> i64 {
    ret f
}
fn run(let f: Fn(let i64) -> i64, let p: par Fn(let i64) -> i64, let h: Fn(let Fn(let i64) -> i64) -> i64) -> i64 {
    let a: i64 = both(let f)
    let g: par Fn(let i64) -> i64 = f
    let b: Box = Box { f: f }
    let c: i64 = both(let inc)
    let k: Fn(let par Fn(let i64) -> i64) -> i64 = h
    let m: Fn(let Fn(let i64) -> i64) -> i64 = both
    let l: Fn(let Fn(let i64) -> i64) -> i64 = fn [](let q: par Fn(let i64) -> i64) -> i64 {
        ret 0
    }
    let d: i64 = both(let p)
    let e: Fn(let i64) -> i64 = p
    let n: Fn(let Fn(let i64) -> i64) -> i64 = h
    let o: Fn(let par Fn(let i64) -> i64) -> i64 = fn [](let q: Fn(let i64) -> i64) -> i64 {
        ret 0
    }
    let r: par Fn(let i64) -> i64 = fn [](let x: i64) -> i64 {
        ret x
    }
    let s: i64 = both(let r)
    ret a
}
";
    assert_eq!(codes(src), at("E201", &[10, 13, 14, 15, 16, 18, 19]));
}

#[test]
fn a_closure_literal_that_writes_fail_fits_only_a_type_that_admits_it() {
    // A literal's written `fail` is its failure (R1200), covariant where the type has a `fail`
    // (R1506); one that writes none raises into the type's, and one bound at a type without
    // `fail` is fail-transparent (R1339).
    let src = "record Bad { code: i64 }
record Other { code: i64 }
fn check(let v: i64) -> i64 fail Bad {
    ret v
}
fn run(let w: i64) -> Fn(let i64) -> i64 fail Bad | Other {
    let k: Fn(let i64) -> i64 fail Other = fn [](let v: i64) -> i64 fail Bad {
        let r: i64 = check(let v)?
        ret r
    }
    var j: Fn(let i64) -> i64 fail Other = fn [](let v: i64) -> i64 {
        ret v
    }
    j = fn [](let v: i64) -> i64 fail Bad | Other {
        let r: i64 = check(let v)?
        ret r
    }
    let inherits: Fn(let i64) -> i64 fail Bad = fn [](let v: i64) -> i64 {
        let r: i64 = check(let v)?
        ret r
    }
    let same: Fn(let i64) -> i64 fail Bad = fn [](let v: i64) -> i64 fail Bad {
        let r: i64 = check(let v)?
        ret r
    }
    let narrower: Fn(let i64) -> i64 fail Bad | Other = fn [](let v: i64) -> i64 fail Bad {
        let r: i64 = check(let v)?
        ret r
    }
    ret narrower
}
fn transparent(let w: i64) -> i64 fail Bad {
    let t: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 fail Bad {
        let r: i64 = check(let v)?
        ret r
    }
    let n: i64 = t(let w)?
    ret n
}
";
    assert_eq!(codes(src), at("E201", &[8, 15]));
}

/// A function value in a field of a generic record or sum has the type the record's arguments
/// give it, as a field of any other type has (#4830).
#[test]
fn a_field_of_a_generic_record_is_read_at_its_arguments() {
    let src = |want: &str| {
        format!(
            "record Box[T: Type] {{ get: Fn() -> T }}

record Pair[A: Type, B: Type] {{ first: Box[B], second: A }}

fn take(let p: Pair[Str, i64]) -> Unit {{
    let f: Fn() -> {want} = p.first.get
    let _v: {want} = f()
    ret ()
}}
"
        )
    };
    assert_eq!(codes(&src("i64")), []);
    assert_eq!(codes(&src("Str")), at("E201", &[7]));
}
