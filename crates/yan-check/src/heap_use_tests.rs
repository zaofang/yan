//! E301 for memory on platform `freestanding` before a handler of `alloc` (R1616).

use crate::{Build, check_build};

/// The lines of the E301 findings in `body`, on platform `freestanding`.
fn lines(items: &str, main: &str) -> Vec<u32> {
    let src = format!("module m\n\n{items}\nfn main() -> Unit {{\n{main}\n    ret ()\n}}\n");
    let (m, parsed) = yan_core::parse("m.yir", &src);
    assert!(parsed.is_empty(), "{parsed:?}");
    let m = m.unwrap();
    let build = Build {
        freestanding: true,
        ..Default::default()
    };
    let at = src.lines().position(|l| l.starts_with("fn main")).unwrap() as u32 + 1;
    let ds = check_build("m.yir", &src, &m, build, &[]);
    let hosted = check_build("m.yir", &src, &m, Build::default(), &[]);
    assert!(hosted.iter().all(|d| d.code != "E301"), "{hosted:?}");
    (ds.iter())
        .map(|d| {
            assert_eq!(d.code, "E301", "{d:?}");
            d.span.line.saturating_sub(at)
        })
        .collect()
}

const TEXT: &str = "    let s: Str = std.text.concat(let \"a\", let \"b\")";

#[test]
fn a_std_call_that_gives_text_needs_memory() {
    assert_eq!(lines("", TEXT), [1]);
    // Literal text and a number need none.
    let none = "    let s: Str = \"a\"\n    let n: i64 = std.text.byte_len(let s)";
    assert_eq!(lines("", none), [0u32; 0]);
}

#[test]
fn the_first_place_in_each_body_reached_is_reported() {
    let f = format!("fn f() -> Unit {{\n{TEXT}\n{TEXT}\n    ret ()\n}}\n");
    let unreached = f.replace("fn f", "fn g");
    let found = lines(&format!("{f}{unreached}"), "    f()");
    assert_eq!(found, [0], "one, above `main`");
}

#[test]
fn a_block_of_with_alloc_needs_none_and_neither_do_its_calls() {
    let items = format!(
        "fn f() -> Unit {{\n{TEXT}\n    ret ()\n}}\n\n\
         fn serve(let op: i64, let b: Ptr[u8], let s: i64, let a: i64, let n: i64) -> Ptr[u8] {{\n    ret b\n}}\n"
    );
    let bound = format!(
        "    unsafe {{\n    with alloc = serve {{\n        f()\n    {TEXT}\n    }}\n    }}"
    );
    assert_eq!(lines(&items, &bound), [0u32; 0]);
    assert_eq!(lines(&items, &format!("{bound}\n{TEXT}")), [7]);
    assert_eq!(lines(&items, &format!("{bound}\n    f()")), [0]);
}

#[test]
fn boxes_and_copies_need_memory() {
    let items = "trait Work {\n    fn work(let self: Self) -> i64\n}\n\n\
                 record P { n: i64 }\n\n\
                 impl Work for P {\n    fn work(let self: P) -> i64 {\n        let v: i64 = self.n\n        ret v\n    }\n}\n\n\
                 sum L { End, Cell { n: i64, rest: L } }\n\n\
                 record Q { p: P, s: Str }\n";
    let p = "    let p: P = P { n: 1 }\n";
    assert_eq!(
        lines(items, &format!("{p}    let q: P = copy p")),
        [0u32; 0]
    );
    let dynamic = format!("{p}    let d: dyn Work = dyn copy p");
    assert_eq!(lines(items, &dynamic), [2]);
    let cell = "    let e: L = End\n    let l: L = Cell { n: 1, rest: e }";
    assert_eq!(lines(items, cell), [2]);
    let held = format!("{p}    let q: Q = Q {{ p: p, s: \"a\" }}\n    let r: Q = copy q");
    assert_eq!(lines(items, &held), [3]);
}

#[test]
fn an_operation_of_a_capability_is_the_handlers() {
    let items = format!(
        "record Out {{ n: i64 }}\n\nimpl Io for Out {{\n    fn print(let self: Out, let s: Str) -> Unit {{\n    {TEXT}\n        ret ()\n    }}\n}}\n"
    );
    let bound = "    let o: Out = Out { n: 1 }\n    with io = o {\n        std.io.print(cap io, let \"a\")\n    }";
    assert_eq!(lines(&items, bound), [0]);
    assert_eq!(lines(&items, "    ret ()"), [0u32; 0]);
}

/// A program that binds an allocator at line 3 of `main`, after `before`, for the block `inside`.
fn bound(items: &str, before: &str, inside: &str, after: &str) -> Vec<u32> {
    let handler = "fn serve(let op: i64, let b: Ptr[u8], let s: i64, let a: i64, let n: i64) -> Ptr[u8] {\n    ret b\n}\n";
    let main = format!(
        "{before}\n    unsafe {{\n    with alloc = serve {{\n{inside}\n    }}\n    }}\n{after}"
    );
    lines(&format!("{handler}\n{items}"), &main)
}

const NONE: &str =
    "    let z: Fn() -> i64 = fn []() -> i64 {\n        ret 0\n    }\n    var f: Fn() -> i64 = z";

/// A closure `g` whose body makes a text, on its second line.
const MAKES: &str = "    let g: Fn() -> i64 = fn []() -> i64 {\n        let s: Str = std.text.concat(let \"a\", let \"b\")\n        let n: i64 = std.text.byte_len(let s)\n        ret n\n    }";

#[test]
fn a_closure_that_leaves_the_block_needs_memory_after_it() {
    let call = "    let n: i64 = f()";
    assert_eq!(bound("", NONE, &format!("{MAKES}\n    f = g"), call), [8]);
    // One that stays runs under the block's handler, also where another function calls it.
    let run = "fn run(let g: Fn() -> i64) -> i64 {\n    let n: i64 = g()\n    ret n\n}\n";
    let stays = format!("{MAKES}\n    let n: i64 = g()\n    let m: i64 = run(let g)");
    assert_eq!(bound(run, NONE, &stays, call), [0u32; 0]);
}

#[test]
fn a_closure_leaves_in_what_can_hold_one() {
    let items = "record Held { f: Fn() -> i64 }\n\nrecord Plain { n: i64 }\n\n\
                 fn put(inout h: Held, let g: Fn() -> i64) -> Unit {\n    h.f = g\n    ret ()\n}\n\n\
                 fn count(inout p: Plain) -> Unit {\n    p.n = 1\n    ret ()\n}\n";
    let before =
        format!("{NONE}\n    var h: Held = Held {{ f: f }}\n    var p: Plain = Plain {{ n: 0 }}");
    let put = format!("{MAKES}\n    put(inout h, let g)");
    assert_eq!(bound(items, &before, &put, ""), [10]);
    let field = format!("{MAKES}\n    h.f = g");
    assert_eq!(bound(items, &before, &field, ""), [10]);
    let other = format!("{MAKES}\n    count(inout p)\n    p.n = 2\n    let n: i64 = g()");
    assert_eq!(bound(items, &before, &other, ""), [0u32; 0]);
}

#[test]
fn a_function_from_outside_may_store_a_closure_it_is_given() {
    let items = "fn put(inout slot: Fn() -> i64, let g: Fn() -> i64) -> Unit {\n    slot = g\n    ret ()\n}\n";
    let before = format!(
        "{NONE}\n    let keep: Fn(let Fn() -> i64) -> Unit = fn [inout f](let g: Fn() -> i64) -> Unit {{\n        put(inout f, let g)\n        ret ()\n    }}\n    let add: Fn(let i64) -> i64 = fn [](let n: i64) -> i64 {{\n        ret n\n    }}"
    );
    let given = format!("{MAKES}\n    keep(let g)");
    assert_eq!(bound(items, &before, &given, ""), [15]);
    // One that is given no function stores none.
    let number = format!("{MAKES}\n    let n: i64 = g()\n    let m: i64 = add(let n)");
    assert_eq!(bound(items, &before, &number, ""), [0u32; 0]);
}

#[test]
fn a_function_named_as_a_value_is_one_made() {
    let text = format!("fn t() -> i64 {{\n{TEXT}\n    ret 0\n}}\n");
    assert_eq!(bound(&text, NONE, "    f = t", "").len(), 1);
    assert_eq!(
        bound(
            &text,
            NONE,
            "    let g: Fn() -> i64 = t\n    let n: i64 = g()",
            ""
        ),
        [0u32; 0]
    );
    let main = "    let g: Fn() -> i64 = t\n    let n: i64 = g()";
    assert_eq!(lines(&text, main).len(), 1, "called with no block");
}
