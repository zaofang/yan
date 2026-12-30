//! A capability's sharing class (7.1, R342): a trait of the module that a `cap` parameter names
//! is an exclusive capability, whose operations are `inout` accesses of it (4.3), so two `par`
//! branches that use it are E402, and a closure that captures it is not Sync (6.4), so passing
//! it to a `par` parameter or borrowing it from two `par` branches is E417 (R436, R1292). A std
//! capability is split, shared or ambient, so branches use it at once (#2371).

use crate::check;

const PRELUDE: &str = "trait Counter {
    fn bump(let self: Self) -> i64
}
trait Gauge {
    fn read(let self: Self) -> i64
}
fn one(cap counter: Counter) -> i64 {
    let r: i64 = bump(let counter)
    ret r
}
fn both(cap counter: Counter, let f: par Fn(let i64) -> i64) -> i64 {
    par {
        { let a: i64 = f(let 1) }
        { let b: i64 = f(let 2) }
    }
    let c: i64 = add_checked_i64(let a, let b)
    ret c
}
fn both_io(cap io: Io, let f: par Fn(let i64) -> i64) -> i64 {
    par {
        { let a: i64 = f(let 1) }
        { let b: i64 = f(let 2) }
    }
    let c: i64 = add_checked_i64(let a, let b)
    ret c
}
";

/// The errors of `src` after `PRELUDE`, each with its line counted from 1 at the first of `src`.
fn codes(src: &str) -> Vec<(String, u32)> {
    let src = format!("module t\n{PRELUDE}{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    let skip = 1 + PRELUDE.lines().count() as u32;
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line - skip))
        .collect()
}

/// The error codes of the module `module t` followed by `src`, without `PRELUDE`.
fn alone(src: &str) -> Vec<String> {
    let src = format!("module t\n{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(d.is_empty(), "{d:?}");
    (check("t.yir", &src, &m.unwrap()).into_iter())
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code)
        .collect()
}

fn at(code: &str, line: u32) -> Vec<(String, u32)> {
    vec![(code.to_owned(), line)]
}

#[test]
fn an_exclusive_capability_used_in_two_branches_is_e402() {
    let op = "fn f(cap counter: Counter) -> Unit {
    par {
        { let a: i64 = bump(let counter) }
        { let b: i64 = bump(let counter) }
    }
    ret ()
}
";
    assert_eq!(codes(op), at("E402", 4));
    // Passing it to a callee that declares it uses it as an operation does.
    let call = op.replace("bump(let counter)", "one(cap counter)");
    assert_eq!(codes(&call), at("E402", 4));
    let mixed = op.replacen("bump(let counter)", "one(cap counter)", 1);
    assert_eq!(codes(&mixed), at("E402", 4));
}

#[test]
fn one_branch_or_two_capabilities_conflict_with_nothing() {
    let one_branch = "fn f(cap counter: Counter) -> Unit {
    par {
        { let a: i64 = bump(let counter) }
        { let b: i64 = 2 }
    }
    ret ()
}
";
    assert_eq!(codes(one_branch), []);
    let two = "fn f(cap counter: Counter, cap gauge: Gauge) -> Unit {
    par {
        { let a: i64 = bump(let counter) }
        { let b: i64 = read(let gauge) }
    }
    let c: i64 = bump(let counter)
    let d: i64 = bump(let counter)
    ret ()
}
";
    assert_eq!(codes(two), []);
}

#[test]
fn std_capabilities_are_used_by_branches_at_once() {
    let src = "fn f(cap io: Io, cap time: Time) -> Unit {
    par {
        { std.io.print(cap io, let \"a\") }
        { std.io.print(cap io, let \"b\") }
    }
    par {
        { let a: Instant = std.time.now(cap time) }
        { let b: Instant = std.time.now(cap time) }
    }
    ret ()
}
";
    assert_eq!(codes(src), []);
}

#[test]
fn a_closure_that_captures_an_exclusive_capability_is_not_sync() {
    let arg = "fn f(cap counter: Counter) -> i64 {
    let h: par Fn(let i64) -> i64 = fn [let counter](let x: i64) -> i64 {
        let y: i64 = bump(let counter)
        ret y
    }
    let r: i64 = both(cap counter, let h)
    ret r
}
";
    assert_eq!(codes(arg), at("E417", 6));
    // Through a call in its body: the capability it passes is a capture all the same.
    let via = arg.replace("bump(let counter)", "one(cap counter)");
    assert_eq!(codes(&via), at("E417", 6));
    // A std capability keeps it Sync.
    let std_cap = "fn f(cap io: Io) -> i64 {
    let h: par Fn(let i64) -> i64 = fn [let io](let x: i64) -> i64 {
        std.io.print(cap io, let \"x\")
        ret x
    }
    let r: i64 = both_io(cap io, let h)
    ret r
}
";
    assert_eq!(codes(std_cap), []);
}

#[test]
fn a_closure_with_an_exclusive_capability_borrowed_by_two_branches_is_e417() {
    let src = "fn f(cap counter: Counter) -> Unit {
    let h: par Fn(let i64) -> i64 = fn [let counter](let x: i64) -> i64 {
        let y: i64 = bump(let counter)
        ret y
    }
    par {
        { let a: i64 = h(let 1) }
        { let b: i64 = h(let 2) }
    }
    ret ()
}
";
    assert_eq!(codes(src), at("E417", 8));
}

#[test]
fn a_copied_capability_trait_is_exclusive_and_no_trait_is_not() {
    // A sibling module's or a dependency's capability: the linker copies its trait in under its
    // qualified name, beside the functions that use it, and the `cap` type names it bare.
    let src = "trait counting.Meter {
    fn read(let self: Self) -> i64
}
fn other(cap meter: Meter) -> i64 {
    ret 1
}
fn f(cap meter: Meter) -> i64 {
    par {
        { let a: i64 = other(cap meter) }
        { let b: i64 = other(cap meter) }
    }
    let h: par Fn(let i64) -> i64 = fn [let meter](let x: i64) -> i64 {
        let y: i64 = other(cap meter)
        ret y
    }
    let r: i64 = both_meter(cap meter, let h)
    ret r
}
fn both_meter(cap meter: Meter, let f: par Fn(let i64) -> i64) -> i64 {
    let r: i64 = f(let 1)
    ret r
}
";
    assert_eq!(
        codes(src),
        [("E402".to_owned(), 10), ("E417".to_owned(), 16)]
    );
    // With no trait the module holds, the capability is a library's or a built-in's: shared.
    let traitless = &src[src.find("fn other").unwrap()..];
    assert_eq!(codes(traitless), []);
}

#[test]
fn the_class_follows_the_module_s_own_trait_over_a_built_in_name() {
    // The module's own `Io` is a user capability; a record named like one changes nothing.
    let own = "trait Io {
    fn poke(let self: Self) -> i64
}
fn f(cap io: Io) -> Unit {
    par {
        { let a: i64 = poke(let io) }
        { let b: i64 = poke(let io) }
    }
    ret ()
}
";
    assert_eq!(alone(own), ["E402"]);
    // A record named like a capability another module declares leaves that capability exclusive
    // and std's `io` and `time` shared.
    let record = "record Meter { n: i64 }
trait counting.Meter {
    fn read(let self: Self) -> i64
}
fn other(cap meter: Meter) -> i64 {
    ret 1
}
fn g(cap meter: Meter) -> Unit {
    par {
        { let a: i64 = other(cap meter) }
        { let b: i64 = other(cap meter) }
    }
    ret ()
}
fn f(cap io: Io, cap time: Time) -> Unit {
    let m: Meter = Meter { n: 1 }
    par {
        { std.io.print(cap io, let \"a\") }
        { let a: Instant = std.time.now(cap time) }
        { let b: Instant = std.time.now(cap time) }
    }
    ret ()
}
";
    assert_eq!(alone(record), ["E402"]);
}

#[test]
fn a_foreign_library_capability_is_shared() {
    let src = "unsafe extern \"C\" lib c link \"c\" {
    unsafe fn abs(x: i32) -> i32
}
fn g(cap c: C) -> i64 {
    ret 1
}
fn f(cap c: C) -> Unit {
    par {
        { let a: i64 = g(cap c) }
        { let b: i64 = g(cap c) }
    }
    ret ()
}
";
    assert_eq!(codes(src), []);
}

#[test]
fn a_plain_trait_is_no_capability() {
    // Only a `cap` position makes a trait a capability: the structural facts do not declare a
    // trait, so `dyn` of one keeps its auto traits and its layout facts.
    let src = "module t
trait Show {
    fn show(let self: Self) -> i64
}
record P { n: i64 }
";
    let (m, _) = yan_core::parse("t.yir", src);
    let decls = yan_core::facts::decls(&m.unwrap().items);
    assert!(decls.contains_key("P") && !decls.contains_key("Show"));
    let dyn_in_branches = "trait Show {
    fn show(let self: Self) -> i64
}
fn f(let x: dyn Show) -> Unit {
    par {
        { let a: i64 = Show.show(let x) }
        { let b: i64 = Show.show(let x) }
    }
    ret ()
}
";
    assert_eq!(alone(dyn_in_branches), Vec::<String>::new());
}
