//! An actor's state is Send (R1552), and so is a handler call's reply (R1553) (6.4, 9.6, #4373):
//! the state moved in by `std.actor.spawn_as`, the state a `std.actor.start` closure makes and
//! what that closure captures, and the result and failure `std.actor.reply` carries back, each by
//! the one by-type computation (R1040) and by what the closures it holds capture. A generic spawn
//! or reply is decided at the calls that instantiate it.

use crate::check;

const PRELUDE: &str = "record A { n: i64 }
record W { r: Rc[i64] }
record B { f: Fn() -> i64 }
record Bad { r: Option[Rc[i64]] }
fn size(let r: Rc[i64]) -> i64 {
    ret 1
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
    let mut out: Vec<u32> = check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code == "E415")
        .map(|d| d.span.line - skip)
        .collect();
    out.sort_unstable();
    out
}

#[test]
fn a_spawned_state_holding_an_rc() {
    let src = "fn f(let r: Rc[i64]) -> Unit {
    let c: Rc[i64] = std.rc.share[i64](let r)
    let w: W = W { r: c }
    var h: Actor[W] = std.actor.spawn_as[W, Block](sink w, let 1024, let 0)
    ret ()
}
";
    assert_eq!(e415(src), [4]);
}

#[test]
fn a_spawned_state_holding_a_closure_that_captures_an_rc() {
    let src = "fn f(let r: Rc[i64]) -> Unit {
    let c: Rc[i64] = std.rc.share[i64](let r)
    let g: Fn() -> i64 = fn [let c]() -> i64 {
        let n: i64 = size(let c)
        ret n
    }
    let b: B = B { f: g }
    var h: Actor[B] = std.actor.spawn_as[B, Block](sink b, let 1024, let 0)
    ret ()
}
";
    assert_eq!(e415(src), [8]);
}

#[test]
fn a_send_state_and_a_closure_of_ints_are_accepted() {
    let src = "fn f(let k: i64) -> Unit {
    let a: A = A { n: k }
    var h: Actor[A] = std.actor.spawn_as[A, Block](sink a, let 1024, let 0)
    let g: Fn() -> i64 = fn [let k]() -> i64 {
        ret k
    }
    let b: B = B { f: g }
    var i: Actor[B] = std.actor.spawn_as[B, Block](sink b, let 1024, let 0)
    ret ()
}
";
    assert!(e415(src).is_empty());
}

#[test]
fn a_start_whose_arguments_or_state_are_not_send() {
    // The start makes a state that is not Send (line 6); a start that makes a Send state
    // from an argument that is not Send captures it (line 12).
    let src = "fn f(let r: Rc[i64]) -> Unit {
    let s: Fn() -> Bad = fn []() -> Bad {
        let b: Bad = mk()
        ret b
    }
    var h: Actor[Bad] = std.actor.start[Bad, Block](sink s, let 0, let 1024, let 0)
    let c: Rc[i64] = std.rc.share[i64](let r)
    let t: Fn() -> A = fn [let c]() -> A {
        let a: A = nk(let c)
        ret a
    }
    var i: Actor[A] = std.actor.start[A, Block](sink t, let 0, let 1024, let 0)
    ret ()
}
fn mk() -> Bad {
    let o: Option[Rc[i64]] = None
    let b: Bad = Bad { r: o }
    ret b
}
fn nk(let c: Rc[i64]) -> A {
    let a: A = A { n: 1 }
    ret a
}
";
    assert_eq!(e415(src), [6, 12]);
}

#[test]
fn a_reply_that_is_not_send() {
    let src = "fn f(let o: Result[W, Stopped]) -> Unit {
    let v: Result[W, Stopped] = copy o
    let w: Result[W, Stopped] = try std.actor.reply[W, Stopped](sink v)
    let k: Result[i64, Stopped] = Ok { value: 1 }
    let n: Result[i64, Stopped] = try std.actor.reply[i64, Stopped](sink k)
    ret ()
}
";
    assert_eq!(e415(src), [3]);
}

#[test]
fn a_generic_spawn_and_reply_are_decided_where_they_are_instantiated() {
    let src = "fn sp[T: Type](let v: T) -> Unit {
    let c: T = copy v
    var h: Actor[T] = std.actor.spawn_as[T, Block](sink c, let 1024, let 0)
    ret ()
}
fn rp[T: Type](let o: Result[T, Stopped]) -> Unit {
    let c: Result[T, Stopped] = copy o
    let v: Result[T, Stopped] = try std.actor.reply[T, Stopped](sink c)
    ret ()
}
fn main(let w: W, let a: A, let ow: Result[W, Stopped], let oa: Result[A, Stopped]) -> Unit {
    sp[W](let w)
    sp[A](let a)
    rp[W](let ow)
    rp[A](let oa)
    ret ()
}
";
    assert_eq!(e415(src), [12, 14]);
}
