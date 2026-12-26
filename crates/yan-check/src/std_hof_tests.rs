//! A std higher-order callee is monomorphized per closure, and so is its capability set (4.6):
//! a closure argument that captures a capability, by name or by passing it to a call (#4368),
//! is no E301 at it, whether the module carries the callee's body (`std.list.map`, `filter`,
//! `fold`) or it is an intrinsic (`sorted`). A user callee still declares what it runs
//! (R1025).

use crate::check;

fn codes(src: &str) -> Vec<(String, u32)> {
    let src = format!("module t\n{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    let d: Vec<_> = d.iter().map(|d| d.render_line(None)).collect();
    assert!(d.is_empty(), "{d:?}");
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line))
        .collect()
}

/// `show` uses `io`; `m`, `f` and `fo` give a closure that calls it to `std.list.map`,
/// `std.list.filter` and `std.list.fold`, with the bodies the elaborator carries.
const HOF: &str = r#"fn show(cap io: Io, let s: i64) -> i64 {
    let _t1: Str = std.fmt.show[i64](let s)
    std.io.print(cap io, let _t1)
    ret s
}

fn m(cap io: Io, let xs: List[i64]) -> List[i64] {
    let _t2: Fn(let i64) -> i64 = fn [](let k: i64) -> i64 {
        let _t1: i64 = show(cap io, let k)
        ret _t1
    }
    let _t3: List[i64] = std.list.map[i64, i64](let xs, let _t2)
    ret _t3
}

fn f(cap io: Io, let xs: List[i64]) -> List[i64] {
    let _t3: Fn(let i64) -> bool = fn [](let k: i64) -> bool {
        let _t1: i64 = show(cap io, let k)
        let _t2: bool = gt_i64(let _t1, let 0)
        ret _t2
    }
    let _t4: List[i64] = std.list.filter[i64](let xs, let _t3)
    ret _t4
}

fn fo(cap io: Io, let xs: List[i64]) -> i64 {
    let _t3: Fn(let i64, let i64) -> i64 = fn [](let a: i64, let k: i64) -> i64 {
        let _t1: i64 = show(cap io, let k)
        let _t2: i64 = add_checked_i64(let a, let _t1)
        ret _t2
    }
    let _t4: i64 = std.list.fold[i64, i64](let xs, let 0, let _t3)
    ret _t4
}

fn std.list.filter[T: Type](let self: List[T], let keep: Fn(let T) -> bool) -> List[T] {
    var _t1: List[T] = std.list.new[T]()
    var out: List[T] = move _t1
    var _i3: i64 = 0
    let _t4: i64 = std.list.len[T](let self)
    loop '_l2 {
        let _t5: bool = ge_i64(let _i3, let _t4)
        if _t5 {
            break '_l2
        }
        let x: T = self[_i3]
        _i3 = add_checked_i64(let _i3, let 1)
        let _t6: bool = keep(let x)
        if _t6 {
            let _t7: T = copy x
            std.list.append[T](inout out, sink _t7)
        }
    }
    ret out
}

fn std.list.fold[T: Type, A: Type](let self: List[T], let init: A, let f: Fn(let A, let T) -> A) -> A {
    var acc: A = copy init
    var _i2: i64 = 0
    let _t3: i64 = std.list.len[T](let self)
    loop '_l1 {
        let _t4: bool = ge_i64(let _i2, let _t3)
        if _t4 {
            break '_l1
        }
        let x: T = self[_i2]
        _i2 = add_checked_i64(let _i2, let 1)
        acc = f(let acc, let x)
    }
    ret acc
}

fn std.list.map[T: Type, U: Type](let self: List[T], let f: Fn(let T) -> U) -> List[U] {
    var _t1: List[U] = std.list.new[U]()
    var out: List[U] = move _t1
    var _i3: i64 = 0
    let _t4: i64 = std.list.len[T](let self)
    loop '_l2 {
        let _t5: bool = ge_i64(let _i3, let _t4)
        if _t5 {
            break '_l2
        }
        let x: T = self[_i3]
        _i3 = add_checked_i64(let _i3, let 1)
        let _t6: U = f(let x)
        std.list.append[U](inout out, sink _t6)
    }
    ret out
}

"#;

/// `src` with each closure also capturing `io` by name.
fn named(src: &str) -> String {
    src.replace("fn [](", "fn [let io](")
}

/// `so` gives a closure that calls `show` to the intrinsic `sorted`, as its `key=` `Option`.
const SORTED: &str = r#"fn so(cap io: Io, let xs: List[i64]) -> List[i64] {
    let _t1: Iter[i64] = std.list.iter[i64](let xs)
    let _t3: Fn(let i64) -> i64 = fn [](let k: i64) -> i64 {
        let _t2: i64 = show(cap io, let k)
        ret _t2
    }
    let _t4: Option[Fn(let i64) -> i64] = Some { value: _t3 }
    let _t5: List[i64] = std.prelude.sorted[i64, i64](let _t1, let _t4, let false)
    ret _t5
}
"#;

#[test]
fn a_std_higher_order_callee_takes_the_closure_capabilities() {
    assert_eq!(codes(HOF), []);
    assert_eq!(codes(&named(HOF)), []);
}

#[test]
fn a_user_higher_order_callee_still_declares_them() {
    let user = "fn apply(let xs: List[i64], let f: Fn(let i64) -> i64) -> List[i64] {
    let ys: List[i64] = std.list.map[i64, i64](let xs, let f)
    ret ys
}
";
    let src = format!("{HOF}{user}").replace(
        "std.list.map[i64, i64](let xs, let _t2)",
        "apply(let xs, let _t2)",
    );
    assert_eq!(codes(&src), [("E301".to_owned(), 13)]);
    let src = format!("{}{user}", named(HOF)).replace(
        "std.list.map[i64, i64](let xs, let _t2)",
        "apply(let xs, let _t2)",
    );
    assert_eq!(codes(&src), [("E301".to_owned(), 13)]);
}

#[test]
fn an_intrinsic_higher_order_callee_takes_them_too() {
    // No E301 at `sorted`, named or through `show`. Building its `key=` `Option` from the
    // closure stores it (4.6), which is E306 for both alike.
    let codes_of = |src: &str| -> Vec<String> {
        codes(&format!("{HOF}{src}"))
            .into_iter()
            .map(|(c, _)| c)
            .collect()
    };
    assert_eq!(codes_of(SORTED), ["E306"]);
    assert_eq!(codes_of(&named(SORTED)), ["E306"]);
}
