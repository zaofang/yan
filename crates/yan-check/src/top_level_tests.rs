//! Top-level values (RFC 0139): E344 for a value with interior mutability or a `lazy` item that
//! is not Sync, E714 for an initializer that takes a capability, and reads of a `lazy` item.

use crate::check;

fn codes(src: &str) -> Vec<(String, u32)> {
    let src = format!("module t\n{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .map(|d| (d.code, d.span.line))
        .collect()
}

const TABLE: &str =
    "fn table() -> List[i64] {\n    let xs: List[i64] = std.list.new[i64]()\n    ret xs\n}\n";

#[test]
fn a_lazy_item_is_read_as_a_view_of_its_value() {
    let src = format!(
        "{TABLE}lazy t.T: List[i64] = t.table\n\
         fn count() -> i64 {{\n    let v: View[List[i64]] = t.T()\n    let n: i64 = std.list.len[i64](let v)\n    ret n\n}}\n\
         fn own() -> List[i64] {{\n    let v: View[List[i64]] = T()\n    let w: View[List[i64]] = v\n    let xs: List[i64] = copy w\n    ret xs\n}}\n"
    );
    assert_eq!(codes(&src), []);
}

#[test]
fn a_lazy_item_takes_no_arguments() {
    let src = format!(
        "{TABLE}lazy t.T: List[i64] = t.table\n\
         fn count() -> i64 {{\n    let n: i64 = 1\n    let v: View[List[i64]] = t.T(let n)\n    ret 0\n}}\n"
    );
    assert_eq!(codes(&src).first().map(|c| c.0.as_str()), Some("E202"));
}

#[test]
fn a_lazy_initializer_has_no_parameters_and_returns_the_value() {
    let wrong = format!("{TABLE}lazy t.T: List[bool] = t.table\n");
    assert_eq!(codes(&wrong), [("E201".into(), 6)]);
    let missing = "lazy t.T: List[i64] = t.nowhere\n";
    assert_eq!(codes(missing), [("E200".into(), 2)]);
    let param = "fn table(let n: i64) -> i64 {\n    ret n\n}\nlazy t.T: i64 = t.table\n";
    assert_eq!(codes(param), [("E201".into(), 5)]);
}

#[test]
fn a_lazy_initializer_uses_no_capability_but_alloc() {
    let io = "fn table(cap io: Io) -> i64 {\n    ret 1\n}\nlazy t.T: i64 = t.table\n";
    assert_eq!(codes(io), [("E714".into(), 5)]);
    let alloc = io.replace("cap io: Io", "cap alloc: Alloc");
    assert_eq!(codes(&alloc), []);
}

#[test]
fn a_top_level_value_with_interior_mutability_is_refused() {
    let cell = "fn mk() -> Cell[i64] {\n    let c: Cell[i64] = mk()\n    ret c\n}\nlazy t.C: Cell[i64] = t.mk\n";
    assert_eq!(codes(cell), [("E344".into(), 6)]);
    let held = "record R {\n    m: Mutex[i64]\n}\nfn mk() -> R {\n    let r: R = mk()\n    ret r\n}\nlazy t.C: R = t.mk\n";
    assert_eq!(codes(held), [("E344".into(), 9)]);
    let konst = "const t.N: Atomic[i64] = 0\n";
    assert!(codes(konst).iter().any(|c| *c == ("E344".into(), 2)));
}

#[test]
fn the_value_of_a_lazy_item_is_sync() {
    let rc =
        "fn mk() -> Rc[i64] {\n    let r: Rc[i64] = mk()\n    ret r\n}\nlazy t.R: Rc[i64] = t.mk\n";
    assert_eq!(codes(rc), [("E344".into(), 6)]);
}
