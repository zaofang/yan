//! An `inout` parameter is a place its function borrows whole and hands back at every exit
//! (4.1, R765; RFC 0216). In the body it moves as an owned local does (4.2): `sink`, `move`, a
//! constructor field, a jump argument or `ret` take it whole, a later read is E401, and a whole
//! assignment fills it again (D1). Each exit of the body that declares it (a `ret` once the
//! returned value is taken, a `fail`, the failing edge of `?` and a `become`) reads it, so one
//! that may have been moved there is E401 at the exit (D2). A field is not moved out of one on
//! its own: the caller would get the rest back with a hole in it (E413, D3).

use yan_core::ast::{Conv, Name, Param};
use yan_diag::Span;

use crate::{Cx, Kind};

impl Cx<'_, '_> {
    /// The bindings of the non-copy `inout` parameters among `params`, just bound.
    pub(crate) fn handed_params(&self, params: &[Param]) -> Vec<yan_flow::Binding> {
        (params.iter())
            .filter_map(|p| match p {
                Param::Value {
                    conv: Conv::Inout,
                    name,
                    ..
                } => self.env.get(name),
                _ => None,
            })
            .filter(|b| !self.is_copy(b.ty.as_ref()))
            .map(|b| b.id)
            .collect()
    }

    /// The body leaves at `at` and hands its `inout` parameters back whole (D2).
    pub(crate) fn hand_back(&mut self, at: Span) {
        let handed = self.handed.clone();
        self.flow.hand_back(&handed, at);
    }

    /// `?` at `at`: its failing edge leaves the body and hands the `inout` parameters back (D2).
    pub(crate) fn may_fail_handing(&mut self, at: Span) {
        let handed = self.handed.clone();
        self.flow.may_fail(&handed, at);
    }

    /// D3: the field `path` of `root` moved out at `at` is E413 when `root` is an `inout`
    /// parameter; true when it was reported.
    pub(crate) fn inout_part(&mut self, root: &Name, path: &[Name], at: Span) -> bool {
        let Some(b) = self.env.get(root) else {
            return false;
        };
        if path.is_empty() || b.kind != Kind::Param(Conv::Inout) {
            return false;
        }
        let field = (b.ty.clone()).and_then(|t| self.field_ty(&t, path));
        if field.as_ref().is_some_and(|t| self.g.ctors.is_copy(t)) {
            return false;
        }
        // How the source writes the part, when a name it binds views it (`v` of a `match`).
        let part =
            (self.written_part(root, path)).unwrap_or_else(|| format!("{root}.{}", path.join(".")));
        let message = yan_diag::message(
            "E413.inout_part",
            &[("part", &part), ("root", &root.to_string())],
        );
        self.err("E413", at, message);
        true
    }
}

#[cfg(test)]
mod tests {
    fn codes(body: &str) -> Vec<(String, u32, u32)> {
        let src = format!("module t\n{EAT}{body}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        crate::check("t.yir", &src, &m.unwrap())
            .into_iter()
            .map(|d| (d.code, d.span.line, d.span.col))
            .collect()
    }

    /// Lines 2 to 6.
    const EAT: &str = "record P { a: List[i64], b: i64 }
fn eat(sink xs: List[i64]) -> i64 {
    let n: i64 = std.list.len[i64](let xs)
    ret n
}
";

    /// D1: moved out and filled again before every exit, the parameter is whole at each.
    #[test]
    fn a_parameter_filled_again_before_each_exit_is_whole() {
        let src = "fn f(inout xs: List[i64], let b: bool) -> i64 fail Str {
    let n: i64 = eat(sink xs)
    if b {
        xs = std.list.new[i64]()
        let e: Str = \"no\"
        fail e
    }
    var ys: List[i64] = std.list.new[i64]()
    std.list.append[i64](inout ys, sink n)
    xs = ys
    ret n
}
fn g(inout xs: List[i64]) -> i64 {
    var i: i64 = 0
    loop 'l {
        let d: bool = ge_i64(let i, let 3)
        if d { break 'l }
        let n: i64 = eat(sink xs)
        xs = std.list.new[i64]()
        i = add_checked_i64(let i, let 1)
    }
    ret i
}
";
        assert_eq!(codes(src), []);
    }

    /// D2: a `ret`, a `fail` and the failing edge of `?` each hand the parameter back.
    #[test]
    fn each_exit_hands_the_parameter_back() {
        let src = "fn f(inout xs: List[i64]) -> i64 {
    let n: i64 = eat(sink xs)
    ret n
}
fn g(inout xs: List[i64]) -> i64 fail Str {
    let n: i64 = eat(sink xs)
    let e: Str = \"no\"
    fail e
}
fn h() -> i64 fail Str {
    ret 1
}
fn k(inout xs: List[i64]) -> i64 fail Str {
    let n: i64 = eat(sink xs)
    let m: i64 = h()?
    xs = std.list.new[i64]()
    ret n
}
";
        assert_eq!(
            codes(src),
            [
                ("E401".into(), 9, 5),
                ("E401".into(), 14, 5),
                ("E401".into(), 21, 18)
            ]
        );
    }

    /// D2: refilled on one path only; `ret xs` moves the value it hands back; `move xs` moves it.
    #[test]
    fn a_path_that_leaves_it_moved_is_e401() {
        let src = "fn f(inout xs: List[i64], let b: bool) -> i64 {
    let n: i64 = eat(sink xs)
    if b {
        xs = std.list.new[i64]()
        ret n
    }
    ret n
}
fn g(inout xs: List[i64]) -> List[i64] {
    ret xs
}
fn h(inout xs: List[i64]) -> i64 {
    let ys: List[i64] = move xs
    let k: i64 = std.list.len[i64](let xs)
    xs = ys
    ret k
}
";
        assert_eq!(
            codes(src),
            [
                ("E401".into(), 13, 5),
                ("E401".into(), 16, 5),
                ("E401".into(), 20, 40)
            ]
        );
    }

    /// D2 for a closure's own `inout` parameter, at the closure's `ret`.
    #[test]
    fn a_closure_hands_back_its_own_inout_parameter() {
        let src = "fn f() -> Unit {
    let c: Fn(inout List[i64]) -> i64 = fn [](inout ys: List[i64]) -> i64 {
        let n: i64 = eat(sink ys)
        ret n
    }
    ret ()
}
";
        assert_eq!(codes(src), [("E401".into(), 10, 9)]);
    }

    /// D3: a field moved out of an `inout` parameter, by `move` or through a `match` binder.
    #[test]
    fn a_field_is_not_moved_out_of_an_inout_parameter() {
        let src = "fn f(inout p: P) -> i64 {
    let a: List[i64] = move p.a
    p.a = std.list.new[i64]()
    let n: i64 = eat(sink a)
    ret n
}
fn g(inout o: Option[List[i64]]) -> i64 {
    jp k(let n: i64) { ret n }
    match o {
        Some { value: v } => {
            let n: i64 = eat(sink v)
            jump k(n)
        }
        None => { jump k(0) }
    }
}
";
        let got: Vec<_> = codes(src).into_iter().map(|(c, l, _)| (c, l)).collect();
        assert_eq!(got, [("E413".into(), 8), ("E413".into(), 17)]);
    }
}
