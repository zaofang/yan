use super::entries;

const INDEX: &str =
    "let t: Map[i64, i64] = std.dict.index[Str, Map[i64, i64]](let d, let \"a\")\n    ";
const KEEP: &str = "fn keep(sink m: Map[i64, i64]) -> i64 {\n    ret 0\n}\n";

/// A function whose dict `d` is read with [`INDEX`] in front of `rest`, after the pass; `None`
/// where the pass leaves the copy.
fn read(rest: &str) -> Option<String> {
    let src = format!(
        "module t\n\n{KEEP}\nfn f(inout d: Map[Str, Map[i64, i64]], let k: i64) -> i64 {{
    var n: i64 = 0
    {INDEX}{rest}
    ret n
}}
"
    );
    let (m, e) = yan_core::parse("t.yir", &src);
    assert!(e.is_empty(), "{e:?}\n{src}");
    let m = m.expect("parses");
    let bad = yan_check::check("t.yir", &src, &m);
    assert!(bad.is_empty(), "{bad:?}\n{src}");
    let out = entries(&m)?;
    let text = yan_core::print(&out);
    let bad = yan_check::check("t.yir", &text, &out);
    assert!(bad.is_empty(), "{bad:?}\n{text}");
    Some(text)
}

const LEN: &str = "n = std.dict.len[i64, i64](let t)\n    ";
const CLEAR: &str =
    "let _: Option[Map[i64, i64]] = std.dict.remove[Str, Map[i64, i64]](inout d, let \"a\")\n    ";

fn views(rest: &str) {
    let text = read(rest).expect("a view");
    assert!(text.contains("d[key \"a\": Str]"), "{text}");
}

fn copies(rest: &str) {
    assert_eq!(read(rest), None, "{rest}");
}

#[test]
fn a_value_that_is_only_read_is_read_where_it_is() {
    views(LEN);
    views("");
    views(&format!("{LEN}{CLEAR}"));
    views("n = std.dict.index[i64, i64](let t, let k)");
    views(&format!(
        "loop 'l {{\n        {LEN}    break 'l\n    }}\n    {CLEAR}"
    ));
    views("let c: Map[i64, i64] = copy t\n    n = keep(sink c)");
}

#[test]
fn a_value_read_after_its_dict_changed_is_a_copy() {
    copies(&format!("{CLEAR}{LEN}"));
    copies(&format!(
        "loop 'l {{\n        {CLEAR}    {LEN}    break 'l\n    }}"
    ));
    copies(&format!("d[key \"a\": Str] = copy t\n    {LEN}"));
    copies(&format!(
        "let g: Fn() -> i64 = fn [inout d]() -> i64 {{\n        {CLEAR}    ret 0\n    }}\n    n = g()\n    {LEN}"
    ));
}

#[test]
fn a_value_that_is_kept_is_a_copy() {
    copies("n = keep(sink t)");
    copies("let o: Option[Map[i64, i64]] = Some { value: t }");
    copies("d = std.dict.new[Str, Map[i64, i64]]()\n    n = std.dict.len[i64, i64](let t)");
    copies(
        "let g: Fn() -> i64 = fn [let t]() -> i64 {\n        let l: i64 = std.dict.len[i64, i64](let t)\n        ret l\n    }\n    n = g()",
    );
}
