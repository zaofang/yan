//! A generic application in Yan Core lists its type arguments (3, #4600, #4581): a call of a
//! std function or a function of the module with another number of them than the callee has
//! type parameters, none included, is E202 at the call, and its value arguments and result are
//! then not compared at an instance it does not name. A call that lists them is unchanged.

use crate::check;

/// `(code, line, col, message)` of each error of the module `t` with `items` from line 2.
fn errors(items: &str) -> Vec<(String, u32, u32, String)> {
    let src = format!("module t\n{items}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line, d.span.col, d.message))
        .collect()
}

/// `(code, line, col)` of each error.
fn at(items: &str) -> Vec<(String, u32, u32)> {
    (errors(items).into_iter())
        .map(|(c, l, k, _)| (c, l, k))
        .collect()
}

fn e(code: &str, line: u32, col: u32) -> (String, u32, u32) {
    (code.into(), line, col)
}

/// Functions of the module, lines 2 to 12, then `main` with `body` from line 15.
fn with_main(body: &str) -> String {
    format!(
        "fn id[T: Type](let x: T) -> T {{
    ret x
}}

fn two[A: Type, B: Type](let a: A, let b: B) -> i64 {{
    ret 0
}}

fn plain(let n: i64) -> i64 {{
    ret n
}}

fn main() -> Unit {{
    let s: Str = \"abc\"
    var xs: List[i64] = std.list.new[i64]()
{body}    ret ()
}}
"
    )
}

#[test]
fn a_std_call_without_its_type_argument_is_e202_only() {
    // The repro of #4600: `s` is no list, but the call names no instance to compare it at.
    let src = with_main("    let n: i64 = std.list.len(let s)\n");
    assert_eq!(at(&src), [e("E202", 17, 18)]);
    let (.., msg) = errors(&src).remove(0);
    assert_eq!(msg, "`std.list.len` takes 1 type argument");
    // A well-typed call without it is E202 too; with it, clean, and a wrong argument is E201.
    let src = with_main("    let n: i64 = std.list.len(let xs)\n");
    assert_eq!(at(&src), [e("E202", 17, 18)]);
    let src = with_main("    let n: i64 = std.list.len[i64](let xs)\n");
    assert_eq!(at(&src), []);
    let src = with_main("    let n: i64 = std.list.len[i64](let s)\n");
    assert_eq!(at(&src), [e("E201", 17, 40)]);
}

#[test]
fn a_std_call_with_too_many_or_too_few_type_arguments_is_e202() {
    let src = with_main(
        "    let n: i64 = std.list.len[i64, Str](let s)
    let d: Map[Str, i64] = std.dict.new[Str, i64]()
    let o: Option[i64] = std.dict.get[Str](let d, let 5)
",
    );
    assert_eq!(at(&src), [e("E202", 17, 18), e("E202", 19, 26)]);
    let (.., msg) = errors(&src).remove(1);
    assert_eq!(msg, "`std.dict.get` takes 2 type arguments");
}

#[test]
fn a_module_call_with_another_number_of_type_arguments_is_e202() {
    // None, too many, too few, and some for a function that takes none (#4581).
    let src = with_main(
        "    let a: Str = id(let s)
    let b: Str = id[Str, i64](let s)
    let c: i64 = two[i64](let s, let s)
    let d: i64 = plain[i64](let 1)
",
    );
    let want = [
        e("E202", 17, 18),
        e("E202", 18, 18),
        e("E202", 19, 18),
        e("E202", 20, 18),
    ];
    assert_eq!(at(&src), want);
    let msgs: Vec<_> = errors(&src).into_iter().map(|(.., m)| m).collect();
    assert_eq!(msgs[0], "`id` takes 1 type argument");
    assert_eq!(msgs[2], "`two` takes 2 type arguments");
    assert_eq!(msgs[3], "`plain` takes 0 type arguments");
}

#[test]
fn a_call_that_lists_its_type_arguments_is_unchanged() {
    let src = with_main(
        "    let a: Str = id[Str](let s)
    let c: i64 = two[i64, Str](let 1, let s)
    let d: i64 = plain(let 1)
    let u: i64 = id[Str](let s)
",
    );
    assert_eq!(at(&src), [e("E201", 20, 18)]);
}

#[test]
fn the_result_of_a_miscounted_call_is_not_compared() {
    // `len`'s result names no type parameter, but the call is E202 alone, not also E201.
    let src = with_main(
        "    let t: Str = std.list.len(let xs)
    let u: i64 = id(let s)
",
    );
    assert_eq!(at(&src), [e("E202", 17, 18), e("E202", 18, 18)]);
}
