//! E017 where an operator or a std function would call a written impl of Eq, Ord, TotalOrd, Hash or
//! Show and runs the derived one (#4825).

use super::check;

const PRELUDE: &str = "module t
record V { x: i64, tag: Str }
record W { v: V }
record Plain { x: i64 }
impl Eq for V {
    fn eq(let self: V, let other: V) -> bool {
        let a: i64 = self.x
        let b: i64 = other.x
        let r: bool = eq_i64(let a, let b)
        ret r
    }
}
impl Show for V {
    fn show(let self: V) -> Str {
        ret \"V!\"
    }
}
fn same[T: Type is Eq](let a: T, let b: T) -> bool {
    let r: bool = std.cmp.eq[T](let a, let b)
    ret r
}
fn through[T: Type is Eq](let a: T, let b: T) -> bool {
    let r: bool = same[T](let a, let b)
    ret r
}
";

/// The trait each E017 for the statements `body` names, with its line from 1.
fn refused(body: &str) -> Vec<(u32, String)> {
    let head = "fn f(let v: V, let w: W, let p: Plain, let vs: List[V]) -> Unit {\n";
    let src = format!("{PRELUDE}{head}{body}\n    ret ()\n}}\n");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(d.is_empty(), "{d:?}");
    let base = (PRELUDE.lines().count() + 1) as u32;
    let found = check("t.yir", &src, &m.expect("parses"));
    let errors = found.iter().filter(|d| d.code.starts_with('E'));
    errors
        .map(|d| {
            assert_eq!(d.code, "E017", "{}", d.render_line(None));
            let tr = d.message.split("`impl ").nth(1).expect("an impl");
            (d.span.line - base, tr.split(' ').next().unwrap().to_owned())
        })
        .collect()
}

fn eq(line: u32) -> (u32, String) {
    (line, "Eq".to_owned())
}

#[test]
fn an_operator_at_the_type_or_one_that_holds_it() {
    let body = "    let a: bool = std.cmp.eq[V](let v, let v)
    let b: bool = std.cmp.eq[W](let w, let w)
    let c: bool = std.cmp.eq[List[V]](let vs, let vs)
    let d: bool = std.cmp.eq[Plain](let p, let p)";
    assert_eq!(refused(body), [eq(1), eq(2), eq(3)]);
}

#[test]
fn a_generic_function_is_refused_at_the_call_that_gives_the_type() {
    let body = "    let a: bool = through[Plain](let p, let p)
    let b: bool = through[V](let v, let v)";
    assert_eq!(refused(body), [eq(2)]);
}

#[test]
fn show_of_the_type_and_no_call_by_name() {
    let body = "    let a: Str = std.fmt.show[V](let v)
    let b: Str = Show.show(let v)
    let c: bool = Eq.eq(let v, let v)";
    assert_eq!(refused(body), [(1, "Show".to_owned())]);
}
