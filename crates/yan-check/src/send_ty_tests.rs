//! A channel payload and an actor message are Send by their own type (6.4, R1040), in Yan Core as
//! in the surfaces: a plain `Rc`, a `MutexGuard` or a record holding an `Rc` on a channel or as a
//! handler's argument is E415 (#4372), and a generic handler or forwarder is checked at the calls
//! that instantiate it, through generic callers (#4371). Generic code at Send types, `Arc` and
//! plain ints stays accepted.

use crate::check;

const PRELUDE: &str = "record Cancelled {}
record A { n: i64 }
record W { r: Rc[i64] }
fn put[T: Type](inout self: A, let v: T) -> i64 {
    let n: i64 = self.n
    ret n
}
fn put_rc(inout self: A, let v: Rc[i64]) -> i64 {
    let n: i64 = self.n
    ret n
}
fn fwd[T: Type](inout tx: Sender[T], let v: T) -> Unit fail Cancelled {
    let c: T = copy v
    std.chan.sender.send[T](inout tx, sink c)?
    ret ()
}
";

/// The E415 lines of `src` after `PRELUDE`, counted from the first of `src`.
fn e415(src: &str) -> Vec<u32> {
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
        .filter(|d| d.code == "E415")
        .map(|d| d.span.line - skip)
        .collect()
}

/// `fn f[U](params)` that calls `call` on the state taken from the actor `a`, as the elaborator
/// lowers `a.m(args)`; `call` is on line 5.
fn handler(tparams: &str, params: &str, call: &str) -> String {
    format!(
        "fn f{tparams}(let a: Actor[A]{params}) -> i64 {{
    let t: Result[A, Stopped] = std.actor.take[A, Block, Stopped](let a)
    match t {{
        Ok {{ value: o }} => {{
            var s: A = o
            let v: i64 = {call}
            std.actor.put[A, Block](let a, sink s)
            ret v
        }}
        Err {{ error: e }} => {{
            ret 0
        }}
    }}
}}
"
    )
}

#[test]
fn a_plain_rc_on_a_channel() {
    let src = "fn f(inout tx: Sender[Rc[i64]], let r: Rc[i64]) -> Unit fail Cancelled {
    let c: Rc[i64] = std.rc.share[i64](let r)
    std.chan.sender.send[Rc[i64]](inout tx, sink c)?
    ret ()
}
";
    assert_eq!(e415(src), [3]);
}

#[test]
fn a_record_holding_an_rc_on_try_send() {
    let src = "fn f(inout tx: Sender[W], let r: Rc[i64]) -> Unit fail Cancelled {
    let c: Rc[i64] = std.rc.share[i64](let r)
    let w: W = W { r: c }
    std.chan.sender.try_send[W](inout tx, sink w)?
    ret ()
}
";
    assert_eq!(e415(src), [4]);
}

#[test]
fn a_guard_on_a_channel() {
    let src = "fn f(let m: Mutex[i64], inout tx: Sender[MutexGuard[i64]]) -> Unit fail Cancelled {
    let g: MutexGuard[i64] = std.sync.mutex.lock[i64](let m)
    std.chan.sender.send[MutexGuard[i64]](inout tx, sink g)?
    ret ()
}
";
    assert_eq!(e415(src), [3]);
}

#[test]
fn a_plain_rc_as_a_message() {
    let src = handler("", ", let r: Rc[i64]", "put_rc(inout s, let r)");
    assert_eq!(e415(&src), [6]);
}

#[test]
fn a_generic_handler_at_its_instantiation() {
    let src = handler("", ", let r: Rc[i64]", "put[Rc[i64]](inout s, let r)");
    assert_eq!(e415(&src), [6]);
}

#[test]
fn a_generic_handler_two_calls_deep() {
    let mut src = handler("[U: Type]", ", let v: U", "put[U](inout s, let v)");
    src.push_str(
        "fn g[V: Type](let a: Actor[A], let v: V) -> i64 {
    let n: i64 = f[V](let a, let v)
    ret n
}
fn h(let a: Actor[A], let r: Rc[i64], let k: i64, let x: Arc[i64]) -> i64 {
    let n: i64 = g[Rc[i64]](let a, let r)
    let m: i64 = g[i64](let a, let k)
    let o: i64 = g[Arc[i64]](let a, let x)
    ret n
}
",
    );
    // The generic bodies are clean; the one call at `Rc` is E415.
    assert_eq!(e415(&src), [20]);
}

#[test]
fn a_generic_forwarder_two_calls_deep() {
    let src = "fn fwd2[U: Type](inout tx: Sender[U], let v: U) -> Unit fail Cancelled {
    fwd[U](inout tx, let v)?
    ret ()
}
fn f(inout tx: Sender[Rc[i64]], let r: Rc[i64], inout tk: Sender[i64], let k: i64) -> Unit fail Cancelled {
    fwd2[Rc[i64]](inout tx, let r)?
    fwd2[i64](inout tk, let k)?
    ret ()
}
";
    assert_eq!(e415(src), [6]);
}

#[test]
fn send_types_stay_accepted() {
    let mut src = handler("", ", let k: i64", "put[i64](inout s, let k)");
    src.push_str(
        "fn g(inout tx: Sender[Arc[i64]], let x: Arc[i64], inout tk: Sender[i64]) -> Unit fail Cancelled {
    let y: Arc[i64] = std.sync.arc.share[i64](let x)
    std.chan.sender.send[Arc[i64]](inout tx, sink y)?
    let k: i64 = 1
    std.chan.sender.send[i64](inout tk, sink k)?
    ret ()
}
",
    );
    assert_eq!(e415(&src), [0_u32; 0]);
}

/// What a generic body shares between tasks is decided at the calls that give the type (R1607,
/// #4801): a parameter that two branches borrow, a method's `self` whose type names its impl's
/// parameter, through a bound too, and a capture of a closure sent or passed to a `par` parameter.
#[test]
fn a_shared_type_parameter_is_decided_at_the_call() {
    let src = "module t
record H[T: Type] { v: T }
trait Two {
    fn two(let self: Self) -> i64
}
impl[T: Type] Two for H[T] {
    fn two(let self: H[T]) -> i64 {
        let n: i64 = both[H[T]](let self)
        ret n
    }
}
fn look[T: Type](let c: T) -> i64 {
    ret 1
}
fn both[T: Type](let c: T) -> i64 {
    par {
        {
            let a: i64 = look[T](let c)
        }
        {
            let b: i64 = look[T](let c)
        }
    }
    ret a
}
fn via[B: Type is Two](let b: B) -> i64 {
    let n: i64 = Two.two(let b)
    ret n
}
fn rc(let c: Rc[i64], let h: H[Rc[i64]], let i: H[i64]) -> i64 {
    let a: i64 = both[Rc[i64]](let c)
    let b: i64 = Two.two(let h)
    let d: i64 = via[H[Rc[i64]]](let h)
    let e: i64 = via[H[i64]](let i)
    ret a
}
";
    let (m, d) = yan_core::parse("t.yir", src);
    assert!(d.is_empty(), "{d:?}");
    let got: Vec<_> = (check("t.yir", src, &m.unwrap()).into_iter())
        .map(|d| (d.code, d.span.line))
        .collect();
    let want = [31, 32, 33].map(|l| ("E417".to_owned(), l));
    assert_eq!(got, want);
}
