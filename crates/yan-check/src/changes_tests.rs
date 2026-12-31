//! What a contract reaches (8.4, R1602 to R1604), in Yan Core forms that the conformance cases, which
//! are written in Yan, do not spell.

use super::check;

const PRELUDE: &str = "module t
pub sum Ordering { Relaxed, Acquire, Release, AcqRel, SeqCst }
trait Probe {
    fn look(let self: Self) -> bool
    fn twice(let self: Self) -> bool {
        let a: bool = Probe.look(let self)
        ret a
    }
}
record Plain { n: i64 }
record Tally { hits: Atomic[i64] }
record Pair[T: Type] { a: T, b: T }
impl Probe for Plain {
    fn look(let self: Plain) -> bool {
        ret true
    }
}
impl Probe for Tally {
    fn look(let self: Tally) -> bool {
        let h: Atomic[i64] = self.hits
        let o: Ordering = Ordering.SeqCst {}
        let n: i64 = std.sync.atomic.fetch_add[i64](let h, let 1, let o)
        ret true
    }
}
impl[T: Type is Probe] Probe for Pair[T] {
    fn look(let self: Pair[T]) -> bool {
        let a: T = self.a
        let b: bool = Probe.look(let a)
        ret b
    }
}
";

/// The lines of `body`, from 1, that E621 reports.
fn refused(body: &str) -> Vec<u32> {
    let src = format!("{PRELUDE}{body}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    let base = PRELUDE.lines().count() as u32;
    let found = check("t.yir", &src, &m.expect("parses"));
    let other: Vec<String> = (found.iter())
        .filter(|d| d.code.starts_with('E') && d.code != "E621")
        .map(|d| d.render_line(None))
        .collect();
    assert!(other.is_empty(), "{other:?}");
    let mut lines: Vec<u32> = (found.iter())
        .filter(|d| d.code == "E621")
        .map(|d| d.span.line - base)
        .collect();
    lines.sort_unstable();
    lines
}

#[test]
fn a_clause_asks_the_type_of_each_call() {
    // A default body, an impl with parameters and a caller's own parameter all pass it on.
    let src = "fn seen[T: Type is Probe](let x: T) -> i64
    requires Probe.twice(let x)
{
    ret 1
}
fn on[U: Type is Probe](let x: Pair[U]) -> i64 {
    let n: i64 = seen[Pair[U]](let x)
    ret n
}
fn main(let p: Plain, let t: Tally, let pp: Pair[Plain], let tt: Pair[Tally]) -> Unit {
    let a: i64 = seen[Plain](let p)
    let b: i64 = seen[Tally](let t)
    let c: i64 = on[Plain](let pp)
    let d: i64 = on[Tally](let tt)
    ret ()
}
";
    assert_eq!(refused(src), [12, 14]);
}

#[test]
fn a_type_that_names_itself_ends() {
    let src = "record Tree[T: Type] { v: T, next: Option[Box[Tree[T]]] }
fn same[T: Type is Eq](let x: Tree[T], let y: Tree[T]) -> i64
    requires std.cmp.eq[Tree[T]](let x, let y)
{
    ret 1
}
fn again[T: Type is Eq](let x: Tree[T], let y: Tree[T], let n: i64) -> i64 {
    let r: i64 = same[T](let x, let y)
    ret r
}
impl Eq for Tally {
    fn eq(let self: Tally, let other: Tally) -> bool {
        let b: bool = Probe.look(let self)
        ret b
    }
}
fn main(let i: Tree[i64], let t: Tree[Tally]) -> Unit {
    let a: i64 = again[i64](let i, let i, let 1)
    let b: i64 = again[Tally](let t, let t, let 1)
    ret ()
}
";
    assert_eq!(refused(src), [19]);
}

#[test]
fn a_dyn_value_is_what_its_type_does() {
    // Passed on by a function, as a type argument, and gained by a loop after its call.
    let src = "fn peek(let d: dyn Probe) -> i64
    requires Probe.look(let d)
{
    ret 1
}
fn seen[T: Type is Probe](let x: T) -> i64
    requires Probe.look(let x)
{
    ret 1
}
fn on(let d: dyn Probe) -> i64 {
    let n: i64 = peek(let d)
    ret n
}
fn main(sink p: Plain, sink t: Tally, let u: Tally, sink q: Plain) -> Unit {
    let dp: dyn Probe = dyn move p
    let dt: dyn Probe = dyn move t
    let a: i64 = on(let dp)
    let b: i64 = on(let dt)
    let c: i64 = seen[dyn Probe](let dp)
    let d: i64 = seen[dyn Probe](let dt)
    var v: dyn Probe = dyn move q
    var more: bool = true
    loop 'l {
        let e: i64 = peek(let v)
        if more {
            v = dyn copy u
            more = false
            continue 'l
        } else {
            break 'l
        }
    }
    ret ()
}
";
    assert_eq!(refused(src), [19, 21, 25]);
}

#[test]
fn a_closure_brings_the_impls_of_what_it_holds() {
    let src = "fn apply(let g: Fn(let i64) -> bool) -> i64
    requires g(let 1)
{
    ret 1
}
fn on[T: Type is Probe](let x: T) -> i64 {
    let g: Fn(let i64) -> bool = fn [let x](let n: i64) -> bool {
        let b: bool = Probe.look(let x)
        ret b
    }
    let n: i64 = apply(let g)
    ret n
}
fn main(let p: Plain, let t: Tally) -> Unit {
    let a: i64 = on[Plain](let p)
    let b: i64 = on[Tally](let t)
    ret ()
}
";
    assert_eq!(refused(src), [16]);
}

#[test]
fn a_write_of_its_own_is_no_effect() {
    let src = "fn own(let n: i64) -> bool {
    let a: Atomic[i64] = std.sync.atomic.Atomic[i64](sink 0)
    let t: Tally = Tally { hits: a }
    let b: bool = Probe.look(let t)
    ret b
}
fn f(let n: i64) -> i64
    requires own(let n)
{
    ret n
}
fn g(let t: Tally) -> i64
    requires Probe.look(let t)
{
    ret 1
}
";
    assert_eq!(refused(src), [13]);
}

#[test]
fn a_loop_clause_calls_a_dyn_value() {
    let src = "fn main(sink t: Tally) -> Unit {
    let d: dyn Probe = dyn move t
    loop 'l
        invariant Probe.look(let d)
    {
        break 'l
    }
    ret ()
}
";
    assert_eq!(refused(src), [4]);
}
