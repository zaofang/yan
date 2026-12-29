//! The arguments and results of the `std.ptr` functions have their declarations' types in Yan
//! Core (#4585): a `Ptr[T]` parameter, an `Addr` one, a `list[T]` one, an `int` one, a `T` one
//! and a callback's, and a result bound at another type, are E201 at the argument or the
//! binding. `Addr` is met either way Core spells it, `Addr` or the target's address-width
//! integer the elaborator writes (`u64`), and well-typed calls of every one are clean.

use crate::check;

/// `(code, line, message)` of each error of `main` with `body` from line 3.
fn errors(body: &str) -> Vec<(String, u32, String)> {
    let src = format!("module t\nfn main() -> Unit {{\n{body}    ret ()\n}}\n");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line, d.message))
        .collect()
}

/// The lines of the E201s of `body`, after checking every error is one.
fn e201_lines(body: &str) -> Vec<u32> {
    let es = errors(body);
    assert!(es.iter().all(|(c, ..)| c == "E201"), "{es:?}");
    es.into_iter().map(|(_, l, _)| l).collect()
}

/// Values of each kind the calls below take, from line 3.
const VALUES: &str = "    let s: Str = \"abc\"
    let n: i64 = 4
    let w: u64 = 4096
    let a: Addr = 4096
    var xs: List[i64] = std.list.new[i64]()
    let p: Ptr[i64] = std.ptr.without_provenance[i64](let 4096)
";

#[test]
fn ill_typed_ptr_arguments() {
    let body = format!(
        "{VALUES}    let g: Fn(let Addr) -> Addr = fn [](let x: Addr) -> Addr {{
        ret x
    }}
    let r1: Addr = std.ptr.addr[i64](let s)
    let r2: Ptr[i64] = std.ptr.with_addr[i64](let s, let a)
    let r3: Ptr[i64] = std.ptr.with_addr[i64](let p, let s)
    let r4: Ptr[i64] = std.ptr.without_provenance[i64](let s)
    let r5: Addr = std.ptr.expose_provenance[i64](let s)
    let r6: Ptr[i64] = std.ptr.with_exposed_provenance[i64](let s)
    let r7: Ptr[i64] = std.ptr.as_ptr[i64](let s)
    let r8: Ptr[i64] = std.ptr.offset[i64](let s, let n)
    let r9: Ptr[i64] = std.ptr.offset[i64](let p, let s)
    let r10: Ptr[i8] = std.ptr.cast[i64, i8](let s)
    let r11: Ptr[i64] = std.ptr.map_addr[i64](let s, let g)
    let r12: Addr = std.ptr.addr[i64](let n)
    let r13: Ptr[i64] = std.ptr.without_provenance[i64](let p)
    let r14: Ptr[i64] = std.ptr.with_addr[i64](let p, let n)
    unsafe {{
        let r15: i64 = std.ptr.read[i64](let s)
        let r16: i64 = std.ptr.take[i64](let w)
        std.ptr.write[i64](let s, let n)
        std.ptr.write[i64](let p, let s)
    }}
"
    );
    assert_eq!(
        e201_lines(&body),
        [
            12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30
        ]
    );
    let es = errors(&body);
    assert!(es[0].2.contains("expected `Ptr[i64]`, found Str"), "{es:?}");
    assert!(es[2].2.contains("expected `Addr`, found Str"), "{es:?}");
    assert!(
        es[6].2.contains("expected `List[i64]`, found Str"),
        "{es:?}"
    );
    assert!(es[8].2.contains("expected `i64`, found Str"), "{es:?}");
}

#[test]
fn ill_typed_ptr_callback() {
    let body = format!(
        "{VALUES}    let f: Fn(let Str) -> Str = fn [](let x: Str) -> Str {{
        ret x
    }}
    let q: Ptr[i64] = std.ptr.map_addr[i64](let p, let f)
"
    );
    assert_eq!(e201_lines(&body), [12]);
}

#[test]
fn ptr_results_bound_at_another_type() {
    let body = format!(
        "{VALUES}    let r1: Str = std.ptr.addr[i64](let p)
    let r2: i64 = std.ptr.addr[i64](let p)
    let r3: Str = std.ptr.with_addr[i64](let p, let a)
    let r4: Ptr[i8] = std.ptr.without_provenance[i64](let a)
    let r5: Ptr[i64] = std.ptr.dangling[i8]()
    let r6: Str = std.ptr.as_ptr[i64](let xs)
    let r7: Ptr[i64] = std.ptr.cast[i64, i8](let p)
    unsafe {{
        let r8: Str = std.ptr.read[i64](let p)
    }}
"
    );
    assert_eq!(e201_lines(&body), [9, 10, 11, 12, 13, 14, 15, 17]);
}

#[test]
fn well_typed_ptr_calls_are_clean() {
    // Both spellings of `Addr`: as written, and as the elaborator writes it (`u64`).
    let body = format!(
        "{VALUES}    let r1: Addr = std.ptr.addr[i64](let p)
    let r2: u64 = std.ptr.addr[i64](let p)
    let r3: Ptr[i64] = std.ptr.with_addr[i64](let p, let a)
    let r4: Ptr[i64] = std.ptr.with_addr[i64](let p, let w)
    let r5: Ptr[i64] = std.ptr.with_addr[i64](let p, let 8)
    let r6: Ptr[i64] = std.ptr.without_provenance[i64](let w)
    let r7: Ptr[i64] = std.ptr.without_provenance[i64](let a)
    let r8: Ptr[i32] = std.ptr.dangling[i32]()
    let r9: Addr = std.ptr.expose_provenance[i64](let p)
    let r10: u64 = std.ptr.expose_provenance[i64](let p)
    let r11: Ptr[i64] = std.ptr.with_exposed_provenance[i64](let a)
    let r12: Ptr[i64] = std.ptr.as_ptr[i64](let xs)
    let r13: Ptr[i64] = std.ptr.offset[i64](let r12, let n)
    let r14: Ptr[i64] = std.ptr.offset[i64](let r12, let 1)
    let r15: Ptr[i8] = std.ptr.cast[i64, i8](let p)
    var v: i64 = 1
    let r16: Ptr[i64] = std.ptr.of[i64](inout v)
    let f: Fn(let u64) -> u64 = fn [](let x: u64) -> u64 {{
        ret x
    }}
    let g: Fn(let Addr) -> Addr = fn [](let x: Addr) -> Addr {{
        ret x
    }}
    let r17: Ptr[i64] = std.ptr.map_addr[i64](let p, let f)
    let r18: Ptr[i64] = std.ptr.map_addr[i64](let p, let g)
    unsafe {{
        let r19: i64 = std.ptr.read[i64](let r12)
        let r20: i64 = std.ptr.take[i64](let r12)
        std.ptr.write[i64](let r12, let n)
        std.ptr.write[i64](let r12, let 5)
    }}
"
    );
    assert_eq!(errors(&body), []);
}

#[test]
fn an_unsafe_ptr_operation_still_needs_unsafe() {
    // E903 is unchanged beside the argument check (3, #4584).
    let body = format!("{VALUES}    let r: i64 = std.ptr.read[i64](let p)\n");
    let es = errors(&body);
    assert_eq!(
        es.iter()
            .map(|(c, l, _)| (c.as_str(), *l))
            .collect::<Vec<_>>(),
        [("E903", 9)]
    );
}

#[test]
fn a_module_addr_is_its_own_type() {
    // A module's own `Addr` is not the std declaration's, nor the address-width integer.
    let src = "module t
record Addr { x: i64 }
fn main() -> Unit {
    let p: Ptr[i64] = std.ptr.without_provenance[i64](let 4096)
    let w: u64 = std.ptr.addr[i64](let p)
    ret ()
}
";
    let (m, d) = yan_core::parse("t.yir", src);
    assert!(d.is_empty());
    let es: Vec<_> = check("t.yir", src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line))
        .collect();
    assert_eq!(es, [("E201".to_owned(), 5)]);
}
