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
         fn h(let op: i64, let b: Ptr[u8], let s: i64, let a: i64, let n: i64) -> Ptr[u8] {{\n    ret b\n}}\n"
    );
    let bound =
        format!("    unsafe {{\n    with alloc = h {{\n        f()\n    {TEXT}\n    }}\n    }}");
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
