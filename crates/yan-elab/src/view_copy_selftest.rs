//! A copy of a view local borrows what the local borrows, not the local itself, so rebinding the
//! local while the copy lives is not E402 (4.5, #3357).

use super::*;

/// The Yan Agent program `src`, lowered and checked: the distinct error codes of both passes.
fn codes(src: &str) -> Vec<String> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (m, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
    let checked = yan_check::check("t.yag", src, &m);
    d.iter()
        .chain(&checked)
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code.clone())
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect()
}

const SRC: &str = "def ident[T](x: T) -> T:\n    return x\n\n\
                   pub def main() uses io:\n    xs = [1, 2, 3]\n    ys = [4]\n    v: View[int] = xs\n    w = COPY\n    CHANGE\n    io.print(f\"{len(w)} {len(v)} {len(ys)}\")\n";

#[test]
fn rebinding_a_view_local_frees_nothing_its_copy_views() {
    for copy in ["v", "ident(v)"] {
        let src = SRC.replace("COPY", copy);
        assert!(codes(&src.replace("CHANGE", "v = ys")).is_empty(), "{copy}");
        assert_eq!(
            codes(&src.replace("CHANGE", "xs.clear()")),
            ["E402"],
            "{copy}"
        );
    }
}

#[test]
fn a_copy_of_a_view_local_still_ends_with_what_it_views() {
    let src = "def f() -> View[int]:\n    xs = [1, 2, 3]\n    v: View[int] = xs\n    w = v\n    return w\n\n\
               pub def main() uses io:\n    io.print(f\"{len(f())}\")\n";
    assert_eq!(codes(src), ["E414"]);
}

#[test]
fn a_copy_made_in_a_loop_views_what_the_local_views_on_a_later_iteration() {
    // On the second iteration `w` views `ys` (#3407).
    for copy in ["v", "ident(v)"] {
        let src = format!(
            "def ident[T](x: T) -> T:\n    return x\n\n\
             pub def main() uses io:\n    xs = [1]\n    ys = [2]\n    v: View[int] = xs\n    w: View[int] = xs\n    for i in range(2):\n        w = {copy}\n        v = ys\n    ys.clear()\n    io.print(f\"{{len(w)}}\")\n"
        );
        assert_eq!(codes(&src), ["E402"], "{copy}");
    }
}
