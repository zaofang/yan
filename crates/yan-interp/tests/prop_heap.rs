//! A property test's drawn arguments count against its heap budget as the values they are, not
//! with the stack of the interpreter that draws them (#4093). A binary of its own, so the
//! counting allocator sees no other test's allocations.

#[global_allocator]
static HEAP: yan_interp::MeteredAllocator = yan_interp::MeteredAllocator;

#[test]
fn a_property_test_draws_its_arguments_under_a_small_heap_budget() {
    let src = "module t\nfn test_x(let x: i64, let s: Str) -> Unit {\n ret ()\n}\n";
    let (m, d) = yan_core::parse("t.yir", src);
    assert!(d.is_empty(), "{d:?}");
    let m = m.expect("parses");
    let limits = yan_interp::Limits {
        heap: 64 * 1024,
        ..yan_interp::Limits::default()
    };
    let p = yan_interp::test_prop(
        &m,
        &m,
        "test_x",
        limits,
        &mut Vec::new(),
        &mut 0,
        None,
        7,
        100,
        &[],
    );
    assert!(matches!(p.result, Ok(true)), "{:?}", p.result);
    assert_eq!(p.cases, 100);
}
