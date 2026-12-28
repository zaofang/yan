//! A value that holds a `@linear` value is linear itself, a copy of one is E428, and a generic
//! body given a `@linear` type is read for what it does with it (RFC 0218, `linear_ty`,
//! `linear_targs`).

use crate::check;

fn codes(src: &str) -> Vec<(String, u32)> {
    let src = format!("module t\n{HANDLE}{src}");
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

fn e(code: &str, line: u32) -> (String, u32) {
    (code.to_owned(), line)
}

/// Lines 2 to 8.
const HANDLE: &str = "@linear
record Handle { fd: i64 }
fn close(sink h: Handle) -> i64 {
    ret 0
}
record Pair { h: Handle, n: i64 }
record Box[T: Type] { v: T }
";

#[test]
fn a_record_that_holds_a_linear_field_is_linear() {
    let left = "fn f(sink h: Handle) -> i64 {
    let p: Pair = Pair { h: h, n: 1 }
    ret 0
}
";
    assert_eq!(codes(left), [e("E412", 10)]);
    let taken = "fn f(sink h: Handle) -> i64 {
    let p: Pair = Pair { h: h, n: 1 }
    let k: Handle = move p.h
    let r: i64 = close(sink k)
    ret r
}
";
    assert_eq!(codes(taken), []);
    let generic = "fn f(sink h: Handle) -> i64 {
    let b: Box[Handle] = Box[Handle] { v: h }
    ret 0
}
fn g(sink n: i64) -> i64 {
    let b: Box[i64] = Box[i64] { v: n }
    ret 0
}
";
    assert_eq!(codes(generic), [e("E412", 10)]);
}

#[test]
fn a_list_of_linear_values_is_not_copied_and_its_drop_is_not_tracked() {
    let src = "fn f(let xs: List[Handle]) -> i64 {
    let ys: List[Handle] = copy xs
    ret 0
}
fn g(let xs: List[i64]) -> i64 {
    let ys: List[i64] = copy xs
    ret 0
}
";
    // The copy is E428; the copy's drop is not E412, as a list's length is a run-time fact.
    assert_eq!(codes(src), [e("E428", 10)]);
}

#[test]
fn a_record_that_holds_a_list_of_itself_ends_the_walk() {
    let src = "record Tree { kids: List[Tree], n: i64 }
fn f(let t: Tree) -> i64 {
    let u: Tree = copy t
    ret 0
}
";
    assert_eq!(codes(src), []);
}

#[test]
fn a_generic_body_is_read_for_what_it_does_with_a_linear_type_argument() {
    let src = "fn dup[T: Type](let x: T) -> T {
    let y: T = copy x
    ret y
}
fn leave[T: Type](sink x: T) -> i64 {
    let y: T = move x
    ret 0
}
fn id[T: Type](sink x: T) -> T {
    ret x
}
fn twice[U: Type](let x: U) -> U {
    let y: U = dup[U](let x)
    ret y
}
fn main() -> Unit {
    let h: Handle = Handle { fd: 3 }
    let k: Handle = dup[Handle](let h)
    let a: i64 = leave[Handle](sink k)
    let j: Handle = id[Handle](sink h)
    let m: Handle = twice[Handle](let j)
    let b: i64 = close(sink j)
    let c: i64 = close(sink m)
    let n: i64 = dup[i64](let 1)
    ret ()
}
";
    assert_eq!(codes(src), [e("E428", 26), e("E412", 27), e("E428", 29)]);
}

#[test]
fn a_recursive_generic_body_that_moves_its_argument_keeps_it() {
    let src = "fn down[T: Type](sink x: T, let n: i64) -> T {
    let z: bool = eq_i64(let n, let 0)
    if z {
        ret x
    }
    let m: i64 = sub_checked_i64(let n, let 1)
    let y: T = down[T](sink x, let m)
    ret y
}
fn main() -> Unit {
    let h: Handle = Handle { fd: 3 }
    let k: Handle = down[Handle](sink h, let 2)
    let a: i64 = close(sink k)
    ret ()
}
";
    assert_eq!(codes(src), []);
}

#[test]
fn a_method_of_a_generic_impl_is_read_as_a_function_is() {
    let src = "trait Dup {
    fn dup(let self: Self) -> Self
}
impl[T: Type] Dup for Box[T] {
    fn dup(let self: Box[T]) -> Box[T] {
        let c: Box[T] = copy self
        ret c
    }
}
fn main(sink h: Handle) -> i64 {
    let b: Box[Handle] = Box[Handle] { v: h }
    let c: Box[Handle] = Box.dup(let b)
    let x: Handle = move b.v
    let y: Handle = move c.v
    let r: i64 = close(sink x)
    let s: i64 = close(sink y)
    ret r
}
";
    assert_eq!(codes(src), [e("E428", 20)]);
}

#[test]
fn a_std_function_without_a_body_is_read_from_its_signature() {
    let src = "fn shut(sink o: Option[Handle]) -> i64 {
    ret 0
}
fn f(let xs: List[Handle]) -> i64 {
    let o: Option[Handle] = std.list.get[Handle](let xs, let 0)
    let n: i64 = shut(sink o)
    ret n
}
fn g(sink h: Handle) -> i64 {
    var xs: List[Handle] = std.list.new[Handle]()
    std.list.append[Handle](inout xs, sink h)
    let k: Handle = std.list.pop[Handle](inout xs)
    let n: i64 = close(sink k)
    ret n
}
";
    assert_eq!(codes(src), [e("E428", 13)]);
}

#[test]
fn a_view_is_copied_whole_only_by_a_copy() {
    let src = "fn f(let v: View[Handle]) -> i64 {
    let w: List[Handle] = copy v
    let g: Fn() -> i64 = fn [let v]() -> i64 {
        ret 0
    }
    let xs: List[Handle] = std.list.of_view[Handle](let v)
    ret 0
}
";
    // A `let` capture copies the view, not what it shows; `copy v` and `of_view` copy the
    // elements (4.2).
    assert_eq!(codes(src), [e("E428", 10), e("E428", 14)]);
}

#[test]
fn an_arena_reference_or_a_mut_view_copies_as_itself() {
    let src = "record Holder { r: Ref[Handle], n: i64 }
fn dup[T: Type](let x: T) -> T {
    let y: T = copy x
    ret y
}
fn f(let r: Ref[Handle], let p: Holder, let t: Tuple(Ref[Handle], i64)) -> i64 {
    let a: Ref[Handle] = copy r
    let b: Ref[Handle] = widen copy r
    let c: Ref[Handle] = copy p.r
    let d: Ref[Handle] = copy t._0
    let q: Holder = copy p
    let e: Ref[Handle] = dup[Ref[Handle]](let r)
    let g: Fn() -> i64 = fn [let r]() -> i64 {
        ret 0
    }
    ret 0
}
fn m(let v: MutView[Handle], let w: View[Handle], let xs: List[Handle]) -> i64 {
    let n: MutView[Handle] = copy v
    let o: List[Handle] = copy w
    let ys: List[Handle] = copy xs
    ret 0
}
";
    // A `Ref` or a `MutView` points where the original does and duplicates nothing (R1534,
    // R1542, #4507); a `View`'s copy is the owned list and a list's copy holds its elements.
    assert_eq!(codes(src), [e("E428", 28), e("E428", 29)]);
}

#[test]
fn an_arena_intrinsic_is_read_from_its_signature() {
    let src = "fn f(let a: Arena, sink h: Handle, sink g: Handle) -> i64 {
    let r: Ref[Handle] = std.arena.alloc[Handle](let a, sink h)
    let x: Handle = std.arena.ref.get[Handle](let r)
    let n: i64 = close(sink x)
    std.arena.ref.set[Handle](let r, sink g)
    ret n
}
fn l(let r: Ref[List[Handle]], sink xs: List[Handle]) -> i64 {
    let ys: List[Handle] = std.arena.ref.get[List[Handle]](let r)
    std.arena.ref.set[List[Handle]](let r, sink xs)
    ret 0
}
fn k(let a: Arena, sink s: Str) -> i64 {
    let r: Ref[i64] = std.arena.alloc[i64](let a, sink 1)
    let n: i64 = std.arena.ref.get[i64](let r)
    std.arena.ref.set[i64](let r, sink n)
    let t: Ref[Str] = std.arena.alloc[Str](let a, sink s)
    let u: Str = std.arena.ref.get[Str](let t)
    std.arena.ref.set[Str](let t, sink u)
    ret n
}
";
    // `alloc` and `set` take the handle `sink` and give none back, as nothing takes one out of
    // an arena, so the arena would free it unclosed (E412); `get` makes one from a `let`
    // reference, a copy (E428). A list is not `@linear`, so only its copy is caught (R1535,
    // #4534); an arena of plain values is unchanged.
    assert_eq!(
        codes(src),
        [e("E412", 10), e("E428", 11), e("E412", 13), e("E428", 17)]
    );
}

#[test]
fn a_match_that_binds_every_linear_part_consumes_the_value() {
    let src = "sum Held { One { h: Handle, n: i64 }, Zero }
fn mk(sink h: Handle) -> Held {
    let s: Held = One { h: h, n: 1 }
    ret s
}
fn f(sink h: Handle) -> i64 {
    let s: Held = mk(sink h)
    match s {
        One { h: k, n: _ } => {
            let r: i64 = close(sink k)
            ret r
        }
        Zero => {
            ret 0
        }
    }
}
fn g(sink h: Handle) -> i64 {
    let s: Held = mk(sink h)
    match s {
        One { h: _, n: m } => {
            ret m
        }
        Zero => {
            ret 0
        }
    }
}
";
    // `g` leaves the handle to `_`, so `s` is still owed on that arm.
    assert_eq!(codes(src), [e("E412", 27)]);
}

#[test]
fn a_tuple_is_consumed_when_its_linear_parts_are_taken_out() {
    let src = "fn f(sink h: Handle) -> i64 {
    let t: Tuple(i64, Handle) = (1, h)
    let n: i64 = t._0
    let k: Handle = t._1
    let r: i64 = close(sink k)
    ret r
}
fn g(sink h: Handle) -> i64 {
    let t: Tuple(i64, Handle) = (1, h)
    let n: i64 = t._0
    ret n
}
";
    assert_eq!(codes(src), [e("E412", 17)]);
}
