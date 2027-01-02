//! Yan Agent: lexer (INDENT/DEDENT), parser, syntactic lenient normalizations and canonical printer.

pub use yan_hir as ast;
pub mod decode;
mod grammar;
mod lexer;
mod nested;
mod parser;
mod printer;
pub mod profile;
mod resugar;

pub use grammar::grammar as agent_grammar;
pub use printer::{
    ex_panics as print_ex_panics, expr as print_expr, print, str_lit, ty as print_type,
};

/// `print` with the comments and blank lines of `src`, the text `m` was read from (R376), taken
/// from its syntax tree (R995). The file's leading comment lines are the header, which the
/// printer keeps on its own.
pub fn print_source(m: &ast::Module, src: &str) -> String {
    let header = parser::header(src).count() as u32;
    let comments = yan_cst::Comments::new(&syntax(src).syntax(), header);
    printer::print_with(m, comments)
}

/// The line range of each top-level construct of `src`, decorators included, in source order
/// (18.5).
pub fn tops(src: &str) -> Vec<(u32, u32)> {
    parser::parse_tops(src).2
}

/// The lossless syntax tree of `src` as the lenient reader reads it (R995).
pub fn syntax(src: &str) -> yan_cst::Cst {
    parser::parse_with_syntax(src, false).2
}
pub use resugar::resugar;
use yan_diag::{Applicability, Diagnostic, Severity};

/// `yan fmt` of a `.yag` file (18.5): the canonical text with each top-level construct that holds
/// an error kept byte for byte, and the file's diagnostics. When lexing stops at an unclosed
/// bracket or string, the item holding it and everything after it are kept. The text is `None`
/// when an error lies outside every top-level construct.
pub fn format(file: &str, src: &str) -> (Option<String>, Vec<Diagnostic>) {
    let (m, issues, tops) = parser::parse_tops(src);
    let errors: Vec<u32> = issues
        .iter()
        .filter(|i| i.severity == Severity::Error)
        .map(|i| i.span.line)
        .collect();
    let unclosed = issues
        .iter()
        .filter(|i| i.code == "E102")
        .map(|i| i.span.line)
        .min();
    let diags = diagnostics(file, src, false, issues);
    let text = match m {
        Some(m) if errors.is_empty() => Some(print_source(&m, src)),
        Some(_) => keep_broken(src, &tops, &errors),
        None => unclosed.and_then(|at| keep_tail(file, src, at)),
    };
    (text, diags)
}

/// `src`, whose lexing stopped at an unclosed bracket or string on line `at`, with the items
/// before the one holding it formatted and the rest as written. That item starts at the last
/// line at or before `at` that opens with code, with the decorator and comment lines directly
/// above it; `None` unless a blank line, or the start of the file, precedes it.
fn keep_tail(file: &str, src: &str, at: u32) -> Option<String> {
    let lines: Vec<&str> = src.split_inclusive('\n').collect();
    let code = |l: &str| !l.trim().is_empty() && !l.starts_with([' ', '\t', '#']);
    let mut start = (0..at as usize)
        .rev()
        .find(|&n| lines.get(n).is_some_and(|l| code(l)))?;
    while start > 0 && lines[start - 1].starts_with(['@', '#']) {
        start -= 1;
    }
    if start > 0 && !lines[start - 1].trim().is_empty() {
        return None;
    }
    let (head, tail) = lines.split_at(start);
    let head = head.concat();
    let head = if head.trim().is_empty() {
        String::new()
    } else {
        format(file, &head).0?.trim_end().to_owned() + "\n\n"
    };
    Some(head + &tail.concat())
}

/// `src` formatted with the line ranges in `tops` that hold an error line as written (18.5).
fn keep_broken(src: &str, tops: &[(u32, u32)], errors: &[u32]) -> Option<String> {
    let hole = |k| format!("def {}{k}():\n    pass\n", yan_cst::HOLE);
    yan_cst::keep_broken(src, tops, errors, hole, |held| {
        let (m, issues) = parser::parse(held, false);
        let clean = !issues.iter().any(|i| i.severity == Severity::Error);
        clean.then(|| m.map(|m| print_source(&m, held))).flatten()
    })
}

/// Parse a `.yag` file. `strict` disables the lenient reader (14.4): its deviations become
/// errors where 13 names one, and its notes are not reported.
pub fn parse(file: &str, src: &str, strict: bool) -> (Option<ast::Module>, Vec<Diagnostic>) {
    let (m, issues) = parser::parse(src, strict);
    (m, diagnostics(file, src, strict, issues))
}

/// Parse a bounded query supplied by a host that can impose a wall deadline.
pub fn parse_until(
    file: &str,
    src: &str,
    strict: bool,
    deadline: std::time::Instant,
) -> (Option<ast::Module>, Vec<Diagnostic>) {
    let (m, issues, _) = parser::parse_with_deadline(src, strict, Some(deadline));
    (m, diagnostics(file, src, strict, issues))
}

/// Whether `d` reports a parse stopped by a resource limit (its deadline or the nesting
/// limit) rather than a syntax error in the source.
pub fn is_resource_limit(d: &Diagnostic) -> bool {
    d.message == parser::CANCELLED || d.message == parser::nesting_limit()
}

fn diagnostics(file: &str, src: &str, strict: bool, issues: Vec<lexer::Issue>) -> Vec<Diagnostic> {
    issues
        .into_iter()
        .filter(|i| !(strict && i.severity == Severity::Note))
        .map(|i| {
            let line = src
                .lines()
                .nth(i.span.line.saturating_sub(1) as usize)
                .unwrap_or("");
            let from = (i.span.col.saturating_sub(1) as usize).min(line.len());
            let to = if i.span.end_line == i.span.line {
                (i.span.end_col.saturating_sub(1) as usize).clamp(from, line.len())
            } else {
                line.len()
            };
            let mut d = Diagnostic::error(
                i.code,
                file,
                i.span,
                line.get(from..to).unwrap_or(""),
                i.message,
            );
            d.severity = i.severity;
            if let Some(r) = i.fix {
                let how = if r.auto {
                    Applicability::Auto
                } else {
                    Applicability::Choice
                };
                let title = format!("rename `{}` to `{}`", r.from, r.to);
                d = d.with_edits(how, title, &r.spans, &r.from, &r.to);
            }
            d
        })
        .collect()
}

#[cfg(test)]
mod selftest {
    use super::*;

    fn roundtrip(src: &str) -> String {
        let (m, d) = parse("t.yag", src, false);
        let errors: Vec<_> = d
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.render_line(None))
            .collect();
        assert!(errors.is_empty(), "{errors:#?}");
        let once = print(&m.unwrap());
        let (m2, d2) = parse("t.yag", &once, false);
        let errors: Vec<_> = d2
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.render_line(None))
            .collect();
        assert!(errors.is_empty(), "reparse failed:\n{once}\n{errors:?}");
        assert_eq!(print(&m2.unwrap()), once);
        once
    }

    /// 18.5 broken input: an item that fails to read, or that holds a rejected statement, keeps
    /// its bytes, decorator and comments included, and the items around it are formatted (#3545).
    #[test]
    fn fmt_keeps_a_broken_item_as_written() {
        let neat = |name: &str| format!("def {name}(y: int) -> int:\n    return y\n");
        let messy = |name: &str| format!("def {name}( y:int )->int:\n    return y\n");
        let broken = [
            "@inline\ndef g() -> int  # c\n    return  1\n",
            "def c(x: int) -> int:\n    try:\n        pass\n    except:\n        pass\n    return   x\n",
        ];
        for bad in broken {
            let src = format!("{}\n\n\n{bad}\n# about b\n{}", messy("a"), messy("b"));
            let (text, d) = format("t.yag", &src);
            assert!(d.iter().any(|d| d.severity == Severity::Error));
            let want = format!("{}\n{bad}\n# about b\n{}", neat("a"), neat("b"));
            let text = text.expect("formats around the broken item");
            assert_eq!(text, want);
            assert_eq!(format("t.yag", &text).0.as_deref(), Some(want.as_str()));
        }
    }

    /// A field's own-line and trailing comments stay on the field, and a comment after the last
    /// field stays in the class (#3786).
    #[test]
    fn fmt_keeps_field_comments_in_the_class() {
        let src = "@wire(name=\"slug\")\nclass Row:\n    \"\"\"Doc.\"\"\"\n    id: int  # key\n\n    #: display label\n    label: str = \"x\"\n    # note\n\ndef f() -> int:\n    return 1\n";
        let (text, d) = format("t.yag", src);
        assert!(d.iter().all(|d| d.severity != Severity::Error));
        assert_eq!(text.as_deref(), Some(src));
    }

    /// An unclosed bracket stops lexing; the items before the one holding it are formatted and
    /// the rest is kept as written (18.5).
    #[test]
    fn fmt_keeps_an_unclosed_item_and_the_rest() {
        let tail = "# c\ndef f(p: int,\n    return  p\n\ndef g( ) -> int:\n    return 1\n";
        let src = format!("def a( y:int )->int:\n    return y\n\n\n{tail}");
        let (text, d) = format("t.yag", &src);
        assert!(d.iter().any(|d| d.code == "E102"));
        let want = format!("def a(y: int) -> int:\n    return y\n\n{tail}");
        assert_eq!(text.as_deref(), Some(want.as_str()));
        assert_eq!(format("t.yag", tail).0.as_deref(), Some(tail));
        let glued = "def a() -> int:\n    return 1\nx = (1,\n";
        assert_eq!(format("t.yag", glued).0, None);
    }

    /// A method call's span is its callee, `w.put`, as a function call's is its name, and a
    /// call's statement has the call's span (#2775 item 3).
    #[test]
    fn a_method_call_spans_its_callee() {
        let src = "def f(w: W) -> None:\n    w.put(1)\n    g(2)\n    w.a.put(3)?\n";
        let (m, _) = parse("t.yag", src, false);
        let m = m.expect("parses");
        let ast::ItemKind::Func(f) = &m.items[0].kind else {
            panic!("a function")
        };
        let spans: Vec<(u32, u32, u32)> = (f.body.as_ref().expect("a body").stmts.iter())
            .map(|s| (s.span.line, s.span.col, s.span.end_col))
            .collect();
        assert_eq!(spans, [(2, 5, 10), (3, 5, 6), (4, 5, 12)]);
        let ast::StmtKind::Expr(e) = &f.body.as_ref().expect("a body").stmts[0].kind else {
            panic!("an expression")
        };
        assert_eq!((e.span.col, e.span.end_col), (5, 10));
    }

    #[test]
    fn a_marker_trait_with_no_docstring_is_three_dots() {
        // As a marker impl is written (R1003, #2691 item 4).
        let src = "trait Marked: ...\n\nimpl Marked for int: ...\n";
        assert_eq!(roundtrip(src), src);
    }

    const SAMPLE: &str = r#"# header
"""Module doc."""

class Point:
    x: int
    y: int = 0

type Shape = Circle(r: float) | Dot()

type Err = IoErr | Timeout

type Meters = newtype[float] where value >= 0.0

trait Show[T]:
    def show(x: T) -> str: ...

impl Show[int] for Point:
    def show(x: Point) -> str:
        return f"{x.x}, {{literal}} {x.y:>4}"

limit: int = 10

@inline
pub def f[T: Eq + Hash, n: int](xs: list[int], var acc: int, take s: str, /, **kw: Expr[int]) -> int fail IoErr | Timeout uses io, Kv as cache:
    """Doc."""
    pre len(xs) > 0
    post out >= 0
    ex f([1], &a, "s") == Ok(1) with io = fake_io()
    decreases len(xs)
    cost steps <= 2 * len(xs) + 1, alloc <= len(xs)
    a, b = 1, 2
    total: dict[str, tuple[float, int]] = {}
    acc += -x ** 2 if a else (b if c else d)
    y = d.get(k) else err -> 0
    z = q else return
    w = (a and b) or not c
    v = [x * 2 for x in xs if x > 0]
    u = par [g(x)? for x in xs]
    s2 = {k: v for k, v in d.items()}
    t = {1, 2}
    sl = xs[1:2:3]
    lam = lambda a, b: a + b
    g(dst=&acc, src=xs[0])
    if a: return 1
    elif b:
        pass
    else:
        fail IoErr()
    while i < n:
        invariant i >= 0
        i += 1
    for k, v in d.items():
        continue
    match s:
        case Circle(r=r) if r > 0.0:
            return 1
        case Dot() as d:
            return 2
        case (1, _):
            return 3
    with io = fake_io():
        io.print("x")
    with deadline(10 * ms):
        pass
    par:
        a1 = h(1)
        b1 = h(2)
    par concurrent(limit=4) for x in xs:
        h(x)
    assert a is not None
    ghost g1: int = 1
    become f(xs, &acc, s)

def opt(x: int | None, f: Callable[[int], int, fail(E), uses(io)]) -> int | None:
    return x
"#;

    #[test]
    fn marker_impl_body_round_trips() {
        let src = "trait Marker:\n    \"\"\"Doc.\"\"\"\n\nclass H:\n    n: int\n\nimpl Marker for H: ...\n";
        assert!(roundtrip(src).contains("impl Marker for H: ...\n"));
    }

    #[test]
    fn supertraits_are_class_bases() {
        let src = "trait Ranked[A](Same, m.Shown, Into[A]):\n    def rank(self: Self) -> A: ...\n";
        let m = parse("t.yag", src, true).0.unwrap();
        let ast::ItemKind::Trait(t) = &m.items[0].kind else {
            panic!("a trait")
        };
        let names: Vec<String> = t
            .supers
            .iter()
            .map(|b| match b {
                ast::Bound::Path { path, args } => format!("{}/{}", path.join("."), args.len()),
                ast::Bound::Nat => "Nat".into(),
            })
            .collect();
        assert_eq!(names, ["Same/0", "m.Shown/0", "Into/1"]);
        assert_eq!(roundtrip(src), src);
        assert_eq!(
            roundtrip("trait Plain:\n    \"\"\"Doc.\"\"\"\n"),
            "trait Plain:\n    \"\"\"Doc.\"\"\"\n"
        );
        for bad in [
            "trait X():\n    \"\"\"D.\"\"\"\n",
            "trait X(Eq,):\n    \"\"\"D.\"\"\"\n",
        ] {
            let got: Vec<String> = codes(bad, true).into_iter().map(|c| c.0).collect();
            assert_eq!(got, ["E100"], "{bad}");
        }
    }

    #[test]
    fn every_production_round_trips() {
        let printed = roundtrip(SAMPLE);
        assert!(printed.starts_with("# header\n\n\"\"\"Module doc.\"\"\"\n"));
        assert_eq!(roundtrip(&printed), printed);
    }

    fn reprint(src: &str) -> String {
        let (m, d) = parse("t.yag", src, false);
        assert!(d.is_empty(), "{d:?}");
        print_source(&m.expect("parses"), src)
    }

    #[test]
    fn a_doc_on_the_first_line_stays_on_its_item() {
        for src in [
            "#: A limit.\nlimit: int = 3\n",
            "# Header.\n\n#: A limit.\nlimit: int = 3\n",
        ] {
            assert_eq!(reprint(src), src);
        }
    }

    #[test]
    fn block_sum_keeps_its_layout_and_variant_docs() {
        let src = "type Z = A()\n\n#: A shape.\ntype Shape =\n    #: A circle.\n    | Circle(r: float)\n    | Dot()  # none\n\ntype One = A() | B()\n";
        assert_eq!(reprint(src), src);
    }

    #[test]
    fn comments_and_author_blank_lines_survive_in_bodies() {
        let src = "def f(x: int) -> int:
    # lead

    y = x + 1  # trail


    z = y * 2
    if z > 1:
        z
        # inner
    # outer
    return z
# tail
";
        let want = "def f(x: int) -> int:
    # lead

    y = x + 1  # trail

    z = y * 2
    if z > 1:
        z
        # inner
    # outer
    return z

# tail
";
        let printed = reprint(src);
        assert_eq!(printed, want);
        assert_eq!(reprint(&printed), printed);
    }

    #[test]
    fn long_lines_wrap_inside_brackets() {
        let src = "def f(xs: list[int]) -> int:
    a = compute_the_total_of_items(xs, another_long_argument_name, yet_another_argument_name_here, more)
    return a
";
        let want = "def f(xs: list[int]) -> int:
    a = compute_the_total_of_items(
        xs,
        another_long_argument_name,
        yet_another_argument_name_here,
        more,
    )
    return a
";
        let printed = reprint(src);
        assert_eq!(printed, want);
        assert_eq!(reprint(&printed), printed);
    }

    fn codes(src: &str, strict: bool) -> Vec<(String, u32, u32)> {
        parse("t.yag", src, strict)
            .1
            .into_iter()
            .map(|d| (d.code, d.span.line, d.span.col))
            .collect()
    }

    #[test]
    fn errors_recover_at_items() {
        let src = "def f() -> int:\n    return (1 2)\n\ndef g() -> int:\n    return [1 2]\n";
        assert_eq!(
            codes(src, false),
            [("E100".into(), 2, 15), ("E100".into(), 5, 15)]
        );
    }

    /// R428: `/` and `**` order and keyword patterns are checked after parsing.
    #[test]
    fn parameter_and_pattern_order() {
        let fine = "def f(a: int, /, b: int, **k: int) -> int:\n    match a:\n        case P(1, y=2):\n            return 1\n    return 0\n";
        assert_eq!(codes(fine, false), []);
        let src = "def f(a: int, /, b: int, /) -> int:\n    return a\n\n\
                   def g(**k: int, **j: int) -> int:\n    return 0\n\n\
                   def h(a: int, **k: int, /) -> int:\n    return a\n\n\
                   def m(p: int) -> int:\n    match p:\n        case P(x=1, 2):\n            return 1\n    return 0\n";
        assert_eq!(
            codes(src, false),
            [
                ("E100".into(), 1, 26),
                ("E100".into(), 4, 17),
                ("E100".into(), 7, 25),
                ("E100".into(), 12, 21),
            ]
        );
    }

    #[test]
    fn types_are_spelled_as_yir_in_hir() {
        let src = "def f(x: int, y: list[str] | None, z: sorted_dict[int8, bytes]) -> dict[str, float]:\n    return {}\n";
        let m = parse("t.yag", src, true).0.unwrap();
        let ast::ItemKind::Func(f) = &m.items[0].kind else {
            panic!("a function")
        };
        let names: Vec<String> = f
            .params
            .iter()
            .map(|p| match p {
                ast::Param::Value { ty, .. } => format!("{ty:?}"),
                _ => String::new(),
            })
            .collect();
        assert!(names[0].contains("\"i64\"") && !names[0].contains("\"int\""));
        assert!(
            names[1].contains("\"Option\"")
                && names[1].contains("\"List\"")
                && names[1].contains("\"Str\"")
        );
        assert!(
            names[2].contains("\"SortedMap\"")
                && names[2].contains("\"i8\"")
                && names[2].contains("\"Bytes\"")
        );
        assert_eq!(print(&m), src);
    }

    #[test]
    fn yan_spellings_are_not_yag_types() {
        let src = "def f(x: i64, y: Option[int], z: List[int]) -> Map[str, int]:\n    return {}\n";
        let got: Vec<_> = codes(src, true).into_iter().map(|c| (c.0, c.2)).collect();
        assert_eq!(
            got,
            [
                ("E200".into(), 10),
                ("E200".into(), 18),
                ("E200".into(), 34),
                ("E200".into(), 48)
            ]
        );
        // The lenient reader normalizes `List` (N04) before it reaches HIR.
        assert!(
            !codes("def f(z: List[int]) -> int:\n    return 0\n", false)
                .iter()
                .any(|c| c.0 == "E200")
        );
    }

    #[test]
    fn python_classes_normalize() {
        let src = "@dataclass\nclass P:\n    x: \"P\"\n\n    def m(self, o: P) -> int:\n        return 1\n\nclass E(Exception):\n    pass\n\nShape = P | E\n";
        let got: Vec<_> = codes(src, false).into_iter().map(|c| c.0).collect();
        assert_eq!(got, ["N08", "N19", "N09", "N20", "N20"]);
        let out = print(&parse("t.yag", src, false).0.unwrap());
        assert!(out.contains("def m(self: P, o: P) -> int:"), "{out}");
        assert!(
            out.contains("class E:") && out.contains("type Shape = P | E"),
            "{out}"
        );
        assert!(!codes(src, true).iter().all(|c| c.0.starts_with('N')));
    }

    #[test]
    fn sums_generators_and_constructors_normalize() {
        let src = "type S = A | B\n\nclass P:\n    x: int\n\nclass Q:\n    y: str\n\ntype U = P | Q\n\nclass C:\n    def __init__(self, n: int):\n        self.n = n\n        self.k = 3\n\ndef g(xs: list[int]) -> int:\n    return sum(x for x in xs)\n";
        let got: Vec<_> = codes(src, false).into_iter().map(|c| c.0).collect();
        assert_eq!(got, ["N30", "N18", "N13", "N24"]);
        let out = print(&parse("t.yag", src, false).0.unwrap());
        assert!(out.contains("type S = A() | B()"), "{out}");
        assert!(out.contains("type U = P(x: int) | Q(y: str)"), "{out}");
        assert!(
            out.contains("n: int") && out.contains("k: int = 3"),
            "{out}"
        );
        assert!(!out.contains("__init__"), "{out}");
    }

    #[test]
    fn a_type_of_one_name_is_an_alias() {
        for src in [
            "class P:\n    x: int\n\ntype X = P\n\ndef f() -> int:\n    return P(x=1).x\n",
            "type X = P\n",
        ] {
            let (m, notes) = parse("t.yag", src, false);
            assert!(notes.is_empty(), "{notes:?}");
            assert!(print(&m.unwrap()).contains("type X = P\n"));
        }
    }

    #[test]
    fn a_clause_form_body_becomes_a_match() {
        let src =
            "def f(n: int) -> int:\n    case 0:\n        return 1\n    case k:\n        return k\n";
        let got: Vec<_> = codes(src, false).into_iter().map(|c| c.0).collect();
        assert_eq!(got, ["N29"]);
        let out = print(&parse("t.yag", src, false).0.unwrap());
        assert!(out.contains("match n:"), "{out}");
        assert!(codes(src, true).iter().any(|c| !c.0.starts_with('N')));
    }

    #[test]
    fn a_string_after_a_field_is_its_doc() {
        let src = "class P:\n    x: int\n    \"the x\"\n";
        let got: Vec<_> = codes(src, false).into_iter().map(|c| c.0).collect();
        assert_eq!(got, ["N41"]);
    }

    #[test]
    fn a_multi_for_list_comprehension_becomes_loops() {
        let src = "def f(xs: list[int], ys: list[int]) -> list[int]:\n    return [x * y for x in xs if x > 0 for y in ys]\n";
        assert_eq!(codes(src, false), [("N45".into(), 2, 12)]);
        let out = print(&parse("t.yag", src, false).0.unwrap());
        assert!(
            out.contains("comp_1 = []")
                && out.contains("for x in xs:")
                && out.contains("if x > 0:")
                && out.contains("for y in ys:")
                && out.contains("comp_1.append(x * y)")
                && out.contains("return comp_1"),
            "{out}"
        );
        // Strict keeps E107, and so does a comprehension in a condition.
        assert_eq!(codes(src, true)[0].0, "E107");
        let cond = "def f(xs: list[int]) -> int:\n    if len([x for x in xs for y in xs]) > 1:\n        return 1\n    return 0\n";
        assert_eq!(codes(cond, false)[0].0, "E107");
    }

    #[test]
    fn loose_ex_moves_into_the_function_above() {
        let src =
            "def f(n: int) -> int:\n    \"\"\"Doc.\"\"\"\n    ...\n\nex f(1) == 1\nex f(2) == 2\n";
        assert_eq!(
            codes(src, false),
            [("N32".into(), 5, 1), ("N32".into(), 6, 1)]
        );
        let printed = roundtrip(src);
        assert!(printed.contains("    ex f(1) == 1\n    ex f(2) == 2\n"));
        assert_eq!(
            codes(src, true),
            [("E100".into(), 5, 1), ("E100".into(), 6, 1)]
        );
        assert_eq!(codes("ex f(1) == 1\n", false)[0].0, "E100");
    }

    #[test]
    fn layout_errors() {
        assert_eq!(
            codes("def f() -> int:\n    a = 1; b = 2\n    return a\n", false),
            [("E103".into(), 2, 10)]
        );
        assert_eq!(
            codes("def f() -> int:\n  return 1\n x = 2\n", false)[0].0,
            "E100"
        );
    }

    /// An interpolation is code: the lexer's issues in it are reported where they stand (#2561),
    /// except N03, since single quotes are canonical inside a double-quoted f-string.
    #[test]
    fn lexical_errors_inside_interpolations() {
        for strict in [true, false] {
            assert_eq!(
                codes("y: str = f\"{x\u{200B}}\"\n", strict),
                [("E105".into(), 1, 14)]
            );
            assert_eq!(
                codes("y: str = f\"{x + 1 $}\"\n", strict),
                [("E100".into(), 1, 19)]
            );
            // Inside the braces `;` ends no line, so `y` is not dropped but refused, as in `(x; y)`.
            assert_eq!(
                codes("y: str = f\"{x; y}\"\n", strict),
                [("E103".into(), 1, 14), ("E100".into(), 1, 16)]
            );
            // The lexer stops at the line break in a one-line string: that is the one error.
            assert_eq!(
                codes("y: str = f\"\"\"{'a\nb'}\"\"\"\n", strict),
                [("E102".into(), 1, 15)]
            );
            assert_eq!(codes("y: str = f\"{d['k']}\"\n", strict), []);
        }
    }

    /// An interpolation's braces are a bracket: a line break in a triple-quoted f-string's
    /// interpolation is joined (13.1, PEP 701), never the end of the expression (#2571).
    #[test]
    fn line_breaks_inside_interpolations_are_joined() {
        let f = |body: &str| format!("def f(x: int) -> str:\n    return f\"\"\"{body}\"\"\"\n");
        let printed = roundtrip(&f("{x\n + 100}"));
        assert!(printed.contains("{x + 100}"), "{printed}");
        let printed = roundtrip(&f("a{x +\n    100:>5}b{(x,\n x)}"));
        assert!(printed.contains("a{x + 100:>5}b{(x, x)}"), "{printed}");
        // What follows the expression is refused where it stands, never dropped.
        for strict in [true, false] {
            assert_eq!(codes(&f("{x\n y}"), strict), [("E100".into(), 3, 2)]);
            assert_eq!(codes(&f("{f(x\n}"), strict)[0], ("E102".into(), 2, 16));
        }
    }

    #[test]
    fn statement_after_multiline_brackets() {
        let src = "def f() -> int:\n    xs = [\n        1,\n    ]\n    return len(xs)\n";
        assert_eq!(codes(src, true), []);
    }

    #[test]
    fn prefixes_never_panic() {
        for (i, _) in SAMPLE.char_indices() {
            parse("t.yag", &SAMPLE[..i], false);
        }
    }

    #[test]
    fn re_exports_keep_their_places_and_comments() {
        let src = "# the area\npub use shapes.area as size  # kept\n\npub use shapes.area\n\npub def one() -> int:\n    return 1\n\n# the last\npub use shapes.last\n\n# tail\n";
        let doc = format!("\"\"\"Doc.\"\"\"\n\n{src}");
        assert_eq!(reprint(&doc), doc);
        assert_eq!(reprint("pub use shapes.area\n"), "pub use shapes.area\n");
    }

    /// Every pass, run and golden Yan Agent case parses and round-trips through the printer.
    #[test]
    fn conformance_yag_files_round_trip() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
        let mut stack = vec![root.join("yag"), root.join("golden")];
        let mut n = 0;
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            for e in entries.flatten() {
                let p = e.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().is_some_and(|x| x == "yag")
                    && !p.components().any(|c| c.as_os_str() == "fail")
                {
                    roundtrip(&std::fs::read_to_string(&p).unwrap());
                    n += 1;
                }
            }
        }
        assert!(n == 0 || n > 50, "found {n} files");
    }

    /// A comma list in a subscript is a tuple written bare, as in Python's subscription:
    /// `dict[str, int]` in the index of a codec call is the type `dict[str, int]` (#2830), and
    /// `d[1, 2]` indexes by the tuple `(1, 2)`. A parenthesized tuple keeps its parentheses, and a
    /// trailing comma or a slice in the list is refused, in both modes.
    #[test]
    fn a_comma_list_in_a_subscript_is_a_bare_tuple() {
        let src = "def main() uses io:\n    d = json.parse[dict[str, int]](\"{}\") else err -> {}\n    t = d[1, 2]\n    u = d[(1, 2)]\n    d[1, 2] = 3\n    io.print(f\"{len(d)} {e[i, j]}\")\n";
        assert_eq!(roundtrip(src), src);
        let (m, _) = parse("t.yag", src, true);
        let m = m.expect("parses");
        let ast::ItemKind::Func(f) = &m.items[0].kind else {
            panic!("a function")
        };
        let stmts = &f.body.as_ref().expect("a body").stmts;
        // The arity and parentheses of the first tuple that is a subscript, outside in.
        fn tuple_index(e: &ast::Expr) -> Option<(usize, bool)> {
            match &e.kind {
                ast::ExprKind::Index(_, i) if let ast::ExprKind::Tuple(xs) = &i.kind => {
                    Some((xs.len(), i.paren))
                }
                ast::ExprKind::Index(b, i) => tuple_index(i).or_else(|| tuple_index(b)),
                ast::ExprKind::Fallback(x, _) | ast::ExprKind::Call(x, _) => tuple_index(x),
                _ => None,
            }
        }
        let index = |k: usize| match &stmts[k].kind {
            ast::StmtKind::Assign { value, .. } | ast::StmtKind::Bind { value, .. } => {
                tuple_index(value)
            }
            k => panic!("an assignment: {k:?}"),
        };
        assert_eq!(index(0), Some((2, false)));
        assert_eq!(index(1), Some((2, false)));
        assert_eq!(index(2), Some((2, true)));
        for strict in [true, false] {
            for bad in [
                "    t = d[1,]\n",
                "    t = d[1, 2:3]\n",
                "    t = d[1:2, 3]\n",
            ] {
                let src = format!("def main():\n{bad}");
                let (_, d) = parse("t.yag", &src, strict);
                assert!(
                    d.iter().any(|d| d.code == "E100"),
                    "{bad:?} strict {strict}: {d:?}"
                );
            }
        }
    }
}

#[cfg(test)]
mod syntax_selftest {
    use std::path::{Path, PathBuf};

    fn files(dir: &Path, out: &mut Vec<PathBuf>) {
        for e in std::fs::read_dir(dir).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                files(&p, out);
            } else if p.extension().is_some_and(|x| x == "yag") {
                out.push(p);
            }
        }
    }

    /// The syntax tree of every `.yag` file under conformance/ prints back to its source byte for
    /// byte, and a file that reads cleanly has no skipped text and one item node per item (R995).
    #[test]
    fn syntax_tree_lossless() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
        let mut paths = Vec::new();
        files(&root, &mut paths);
        assert!(paths.len() > 100);
        for p in paths {
            let src = std::fs::read_to_string(&p).unwrap();
            let (m, issues, cst) = crate::parser::parse_with_syntax(&src, false);
            assert_eq!(cst.to_string(), src, "{}", p.display());
            if issues.is_empty()
                && let Some(m) = m
            {
                let tree = cst.syntax();
                let skipped = tree
                    .descendants_with_tokens()
                    .any(|t| t.kind() == yan_cst::Kind::Skipped);
                assert!(!skipped, "{}", p.display());
                let items = tree.children().filter(|n| n.kind() == yan_cst::Kind::Item);
                assert_eq!(items.count(), m.items.len(), "{}", p.display());
            }
        }
    }
}

/// 13.1's lexical safety rule: every E105 character, U+061C (ARABIC LETTER MARK) among them, is
/// refused in a comment and outside a string, as in Yan (#2536).
#[cfg(test)]
mod lexical_safety {
    #[test]
    fn e105_characters_are_refused() {
        for c in [
            '\u{61C}',
            '\u{200E}',
            '\u{200B}',
            '\u{202E}',
            '\u{2067}',
            '\u{E0041}',
        ] {
            for (src, col) in [
                (format!("x: int = 1  # a{c}b\n"), 16),
                (format!("x: int = 1 {c}\n"), 12),
            ] {
                let d = super::parse("t.yag", &src, true).1;
                let e105: Vec<_> = d.iter().filter(|d| d.code == "E105").collect();
                assert_eq!(e105.len(), 1, "U+{:04X} in {src:?}: {d:?}", u32::from(c));
                assert_eq!((e105[0].span.line, e105[0].span.col), (1, col));
            }
        }
    }
}

#[cfg(test)]
mod rename_fix {
    use super::*;

    #[test]
    fn a_camel_case_name_is_renamed_at_every_occurrence() {
        let src = "def addOne(x: int) -> int:\n    return x + 1\n\ndef main() -> int:\n    return addOne(2)\n";
        let (_, d) = parse("t.yag", src, false);
        let e110: Vec<_> = d.iter().filter(|d| d.code == "E110").collect();
        assert_eq!(e110.len(), 1, "{d:?}");
        let fix = &e110[0].fixes[0];
        assert_eq!(fix["title"], "rename `addOne` to `add_one`");
        assert_eq!(fix["applicability"], "auto");
        assert_eq!(fix["edits"].as_array().unwrap().len(), 2);
    }

    #[test]
    fn uses_inside_an_f_string_are_renamed_too() {
        let src = "def addOne(x: int) -> int:\n    return x\n\ndef main() uses io:\n    io.print(f\"{addOne(2)}\")\n";
        let (_, d) = parse("t.yag", src, false);
        let fix = &d.iter().find(|d| d.code == "E110").expect("E110").fixes[0];
        assert_eq!(fix["applicability"], "auto");
        assert_eq!(fix["edits"].as_array().unwrap().len(), 2);
        assert_eq!(fix["edits"][1]["span"]["col"], 17);
    }

    /// An interpolation on a later line of a triple-quoted f-string is placed on its own line, not
    /// counted from the start of the body (#2526): its diagnostics and its rename edits.
    #[test]
    fn interpolations_on_later_lines_keep_their_position() {
        let src = "def addOne(x: int) -> int:\n    return x\n\ndef main() uses io:\n    io.print(f\"\"\"a\n  {addOne(2)} {addOne(3)}\"\"\")\n";
        let (_, d) = parse("t.yag", src, false);
        let fix = &d.iter().find(|d| d.code == "E110").expect("E110").fixes[0];
        let at = |k: usize| {
            let s = &fix["edits"][k]["span"];
            (s["line"].clone(), s["col"].clone())
        };
        assert_eq!(at(1), (6.into(), 4.into()), "{fix}");
        assert_eq!(at(2), (6.into(), 16.into()), "{fix}");
        for strict in [true, false] {
            let d = parse("t.yag", "y: str = f\"\"\"a\n  b{x\"\"\"\n", strict).1;
            let e102: Vec<_> = d.iter().filter(|d| d.code == "E102").collect();
            assert_eq!(e102.len(), 1, "{d:?}");
            assert_eq!((e102[0].span.line, e102[0].span.col), (2, 4));
        }
    }

    #[test]
    fn a_taken_spelling_gets_no_fix() {
        let src =
            "def addOne(x: int) -> int:\n    return x\n\ndef add_one() -> int:\n    return 1\n";
        let (_, d) = parse("t.yag", src, false);
        let e110 = d.iter().find(|d| d.code == "E110").expect("E110");
        assert!(e110.fixes.is_empty(), "{e110:?}");
    }

    /// An interpolation the string ends inside of is E102 at its `{`, in both modes (#2284),
    /// including one whose format spec unbalances the bracket count.
    #[test]
    fn unclosed_interpolation_is_e102() {
        let codes = |src: &str, strict: bool| -> Vec<(String, u32, u32)> {
            parse("t.yag", src, strict)
                .1
                .into_iter()
                .map(|d| (d.code, d.span.line, d.span.col))
                .collect()
        };
        for strict in [true, false] {
            for (src, col) in [
                ("y: str = f\"{x\"\n", 12),
                ("y: str = f\"{1 : ]}\"\n", 12),
                ("y: str = f\"ab{x}{y\"\n", 17),
            ] {
                let got = codes(src, strict);
                assert!(
                    got.contains(&("E102".to_owned(), 1, col)),
                    "{src:?} strict {strict}: {got:?}"
                );
            }
        }
        assert!(codes("y: str = f\"{x}\"\n", true).is_empty());
    }
}
