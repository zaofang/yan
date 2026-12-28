//! A function type, a tuple type or the unit type `()` may be any type argument (15.2 `targ =
//! type`, `fnsig`, `nbase "(" ")"`, R374, R464). 15.1 reads a `(` after a space as SPLPAREN, and
//! a sign as SIGN, only inside a grid. The lexer read every `[...]` as a grid, so the `()` of
//! `List[(str) -> ()]` and the `(int)` of `Map[str, (int) -> int]` were SPLPAREN, which no type
//! takes, and the parser and the grammar's recognizer both refused what `yan view --as yn`
//! printed for `list[Callable[[str], None]]` (E100, #4317, R564). A `[` attached to the token
//! before it opens an index, type-argument or type-parameter list, never a grid.

use yan_yn::ast::{Body, ExprKind, ItemKind};

fn errors(src: &str) -> Vec<String> {
    yan_yn::parse("t.yn", src)
        .1
        .into_iter()
        .filter(|d| d.severity == yan_diag::Severity::Error)
        .map(|d| format!("{} {}:{} {}", d.code, d.span.line, d.span.col, d.message))
        .collect()
}

const TYPES: [&str; 14] = [
    "List[(str) -> ()]",
    "List[() -> ()]",
    "Option[(str) -> ()]",
    "Map[str, (int) -> int]",
    "Map[str, () -> int]",
    "Map[str, (int, int)]",
    "Map[str, ()]",
    "List[(int) -> (int) -> ()]",
    "List[(int) -> int fail str uses io]",
    "List[(int) -> () uses (io, net)]",
    "List[par (int) -> int]",
    "List[once (int) -> int]",
    "View[List[(str) -> ()]]",
    "Result[(int) -> (), str]",
];

#[test]
fn a_function_or_unit_type_argument_parses_and_prints_back() {
    let g = yan_yn::grammar();
    for t in TYPES {
        for src in [
            format!("f(x: {t}) -> int = 1\n"),
            format!("f() -> {t} = g()\n"),
            format!("type R = {{ x: {t} }}\n"),
            format!("type A = {t}\n"),
            format!("f() -> int =\n  let x: {t} = g()\n  1\n"),
        ] {
            assert_eq!(errors(&src), Vec::<String>::new(), "{src}");
            assert!(g.accepts(&src), "grammar rejects:\n{src}");
            let (text, _) = yan_yn::format("t.yn", &src);
            assert_eq!(text.as_deref(), Some(src.as_str()), "printing of {t}");
        }
    }
}

/// The body expression of `f() -> int = <e>`.
fn body(src: &str) -> ExprKind {
    let (m, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{src}: {d:?}");
    let ItemKind::Fn(f) = &m.items[0].kind else {
        panic!("{src}: {:?}", m.items[0].kind)
    };
    match &f.body {
        Body::Expr(e) => e.kind.clone(),
        other => panic!("{src}: {other:?}"),
    }
}

/// A grid still reads a spaced `(` and a sign as new elements, and an index reads them as a
/// call and a binary operator, as before.
#[test]
fn a_grid_still_splits_and_an_index_does_not() {
    for src in ["f() -> int = [a (b)]\n", "f() -> int = [1 -2]\n"] {
        match body(src) {
            ExprKind::Grid(rows) => assert_eq!(rows[0].len(), 2, "{src}"),
            k => panic!("{src}: {k:?}"),
        }
    }
    for src in ["f() -> int = xs[a (b)]\n", "f() -> int = xs[i -1]\n"] {
        match body(src) {
            ExprKind::Index(_, args) => assert_eq!(args.len(), 1, "{src}"),
            k => panic!("{src}: {k:?}"),
        }
    }
    let g = yan_yn::grammar();
    assert!(g.accepts("f() -> int = [a (b)]\n"));
    assert!(g.accepts("f() -> int = [1 -2]\n"));
}
