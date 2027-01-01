//! Subscripts (4.4, R457): inlined `sub at` reads, writes and diagnostics.

use super::*;

fn yn(src: &str) -> (y::Module, Vec<String>) {
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let (m, d) = elaborate(
        "t.yn",
        src,
        &h,
        Options {
            yn: true,
            ..Options::default()
        },
    )
    .expect("supported");
    (
        m,
        d.into_iter()
            .map(|d| format!("{} {}:{}", d.code, d.span.line, d.span.col))
            .collect(),
    )
}

fn run(src: &str) -> String {
    let (m, d) = yn(src);
    assert!(d.iter().all(|d| !d.starts_with('E')), "{d:?}");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    String::from_utf8(out).unwrap()
}

const GRID: &str = "type Grid = { cells: List[int], log: int }\n\n\
    impl Index[int] for Grid\n\
    \x20 sub at(self, i: int) -> int =\n\
    \x20   let j = i * 2\n\
    \x20   yield self.cells[j]\n\
    \x20   self.log += 1\n\n";

#[test]
fn reads_writes_and_post_yield_code_run_once_per_statement() {
    let src = format!(
        "{GRID}main() uses io =\n\
         \x20 var g = Grid(cells: [1, 2, 3, 4, 5, 6], log: 0)\n\
         \x20 g[1] = 20\n\
         \x20 g[2] += 7\n\
         \x20 let v = g[1] + 1\n\
         \x20 print(v)\n\
         \x20 print(g.cells)\n\
         \x20 print(g.log)\n\
         \x20 0\n"
    );
    assert_eq!(run(&src), "21\n[1, 2, 20, 4, 12, 6]\n3\n");
}

#[test]
fn a_branching_body_selects_the_place() {
    let src = "type C = { a: int, b: int }\n\n\
        impl Index[bool] for C\n\
        \x20 sub at(self, k: bool) -> int =\n\
        \x20   if k\n\
        \x20     yield self.a\n\
        \x20   else\n\
        \x20     yield self.b\n\n\
        main() uses io =\n\
        \x20 var c = C(a: 1, b: 2)\n\
        \x20 c[False] += 5\n\
        \x20 print(c[True] + c[False])\n\
        \x20 0\n";
    assert_eq!(run(src), "8\n");
}

#[test]
fn a_read_bound_to_a_new_name_hoists_the_statements_before_the_branch() {
    let src = "type C = { a: int, b: int }\n\n\
        impl Index[int] for C\n\
        \x20 sub at(self, k: int) -> int =\n\
        \x20   let j = k + 1\n\
        \x20   if j > 2\n\
        \x20     yield self.a\n\
        \x20   else\n\
        \x20     yield self.b\n\n\
        main() uses io =\n\
        \x20 var c = C(a: 4, b: 1)\n\
        \x20 let x = c[1]\n\
        \x20 let y = c[5]\n\
        \x20 print(x + y)\n\
        \x20 0\n";
    assert_eq!(run(src), "5\n");
}

#[test]
fn e422_when_a_path_yields_zero_or_two_times() {
    let none = "type C = { a: int }\n\nimpl Index[bool] for C\n\
        \x20 sub at(self, k: bool) -> int =\n\
        \x20   if k\n\
        \x20     yield self.a\n";
    assert_eq!(yn(none).1, ["E422 4:7"]);
    let two = "type C = { a: int }\n\nimpl Index[bool] for C\n\
        \x20 sub at(self, k: bool) -> int =\n\
        \x20   yield self.a\n\
        \x20   yield self.a\n";
    assert_eq!(yn(two).1, ["E422 4:7"]);
}

#[test]
fn e423_when_the_inout_mode_cannot_write_the_yielded_value() {
    let src = "type C = { a: int }\n\nimpl Index[int] for C\n\
        \x20 sub at(self, k: int) -> int =\n\
        \x20   yield self.a + k\n\n\
        f() -> int =\n\
        \x20 var c = C(a: 1)\n\
        \x20 c[0] = 2\n\
        \x20 c[1]\n";
    assert_eq!(yn(src).1, ["E423 5:11"]);
}

#[test]
fn a_lambda_parameter_shadows_a_sub_parameter_in_the_inlined_body() {
    let src = "type Grid = { cells: List[int] }\n\n\
        impl Index[int] for Grid\n\
        \x20 sub at(self, i: int) -> int =\n\
        \x20   let f = (i) -> i\n\
        \x20   let g = (k) -> k + i\n\
        \x20   yield self.cells[f(0) + g(1)]\n\n\
        main() uses io =\n\
        \x20 let g = Grid(cells: [10, 11, 12, 13, 14, 15])\n\
        \x20 print(g[2])\n\
        \x20 0\n";
    assert_eq!(run(src), "13\n");
}

#[test]
fn a_lambda_parameter_does_not_capture_a_substituted_argument() {
    let src = "type Grid = { cells: List[int] }\n\n\
        impl Index[int] for Grid\n\
        \x20 sub at(self, i: int) -> int =\n\
        \x20   let f = (k) -> k + i\n\
        \x20   yield self.cells[f(0)]\n\n\
        main() uses io =\n\
        \x20 let g = Grid(cells: [10, 11, 12, 13])\n\
        \x20 let k = 2\n\
        \x20 print(g[k])\n\
        \x20 0\n";
    assert_eq!(run(src), "12\n");
}

/// The statements of a subscript used in a closure run in the closure: `let x = i + 1` reads the
/// closure's `i`, not the outer one.
#[test]
fn a_subscript_with_statements_runs_in_the_closure_that_uses_it() {
    let src = "type Grid = { cells: List[int] }\n\n\
        impl Index[int] for Grid\n\
        \x20 sub at(self, i: int) -> int =\n\
        \x20   let x = i + 1\n\
        \x20   yield self.cells[x]\n\n\
        main() uses io =\n\
        \x20 let g = Grid(cells: [10, 11, 12, 13])\n\
        \x20 let i = 0\n\
        \x20 let f = (i) -> g[i]\n\
        \x20 print(f(2))\n\
        \x20 0\n";
    assert_eq!(run(src), "13\n");
}

/// A use in a closure whose inlining is one expression stays in the closure.
#[test]
fn a_subscript_of_one_expression_in_a_closure_reads_the_closure_names() {
    let src = "type Grid = { cells: List[int] }\n\n\
        impl Index[int] for Grid\n\
        \x20 sub at(self, i: int) -> int =\n\
        \x20   yield self.cells[i + 1]\n\n\
        main() uses io =\n\
        \x20 let g = Grid(cells: [10, 11, 12, 13])\n\
        \x20 let i = 0\n\
        \x20 let f = (i) -> g[i]\n\
        \x20 print(f(2))\n\
        \x20 0\n";
    assert_eq!(run(src), "13\n");
}

/// A closure parameter that hides the receiver's outer name is the receiver.
#[test]
fn a_subscript_reads_the_receiver_a_closure_binds() {
    let src = "type Grid = { cells: List[int] }\n\n\
        impl Index[int] for Grid\n\
        \x20 sub at(self, i: int) -> int =\n\
        \x20   yield self.cells[i + 1]\n\n\
        main() uses io =\n\
        \x20 let g = Grid(cells: [10, 11, 12, 13])\n\
        \x20 let f = (g) -> g[0]\n\
        \x20 print(f(g))\n\
        \x20 0\n";
    assert_eq!(run(src), "11\n");
}

/// A free `sub` on a closure parameter reads a field of it.
#[test]
fn a_free_sub_reads_a_closure_parameter() {
    let src = "type Grid = { a: int }\n\n\
        sub first(self: Grid) -> int =\n\
        \x20 yield self.a\n\n\
        main() uses io =\n\
        \x20 let f = (g) -> g.first()\n\
        \x20 print(f(Grid(a: 3)))\n\
        \x20 0\n";
    assert_eq!(run(src), "3\n");
}

/// A closure parameter that takes the name of a function the subscript's body calls is refused.
#[test]
fn a_subscript_whose_body_name_a_closure_binds_is_refused() {
    let src = "type Grid = { cells: List[int] }\n\n\
        norm(i: int) -> int = i + 1\n\n\
        impl Index[int] for Grid\n\
        \x20 sub at(self, i: int) -> int =\n\
        \x20   yield self.cells[norm(i)]\n\n\
        main() uses io =\n\
        \x20 let g = Grid(cells: [10, 11, 12, 13])\n\
        \x20 let f = (norm) -> g[norm]\n\
        \x20 print(f(1))\n\
        \x20 0\n";
    let (_, d) = yn(src);
    assert_eq!(d, ["E017 11:21"]);
}

/// A name the subscript body binds itself is not free: a caller binder of the same name still inlines.
#[test]
fn a_subscript_whose_body_binds_a_closure_name_inlines_under_that_name() {
    let src = "type Grid = { cells: List[int] }\n\n\
        impl Index[int] for Grid\n\
        \x20 sub at(self, i: int) -> int =\n\
        \x20   yield self.cells[((k) -> k + 1)(i)]\n\n\
        main() uses io =\n\
        \x20 let g = Grid(cells: [10, 11, 12, 13])\n\
        \x20 let f = (k) -> g[k]\n\
        \x20 print(f(2))\n\
        \x20 0\n";
    assert_eq!(run(src), "13\n");
}

#[test]
fn a_subscript_that_its_body_reaches_again_is_one_error_at_its_name() {
    // By itself and through another, read and written (R1635, #4832).
    let src = "type Row = { xs: List[int] }\n\n\
               sub deep(self: Row, i: int) -> int =\n\x20 yield self.deep(i)\n\n\
               sub left(self: Row, i: int) -> int =\n\x20 yield self.right(i)\n\n\
               sub right(self: Row, i: int) -> int =\n\x20 yield self.left(i)\n\n\
               main() uses io =\n\x20 var r = Row(xs: [1])\n\x20 let y = r.deep(0)\n\
               \x20 io.print(\"\\(y) \\(r.deep(0))\")\n\x20 r.left(0) = 1\n";
    assert_eq!(yn(src).1, ["E431 3:5", "E431 6:5"]);
}

#[test]
fn many_uses_of_a_subscript_are_no_recursion() {
    // More than any bound on the uses in a module, and one use in another's argument.
    let uses = "\x20 n = n + g[0]\n".repeat(5000);
    let src = format!("{GRID}f(g: Grid) -> int =\n\x20 var n = g[g[0]]\n{uses}\x20 n\n");
    assert_eq!(yn(&src).1, Vec::<String>::new());
}

const ROWS: &str = "type Rows = { cells: List[int], wide: int }\n\n\
    sub cell(r: Rows, row: int) -> int =\n\
    \x20 pre row >= 0\n\
    \x20 let at = row * r.wide\n\
    \x20 yield r.cells[at]\n\n\
    next(var n: int) -> int =\n\
    \x20 n += 1\n\
    \x20 n\n\n";

/// The statements of a subscript run after the operands to its left, and only if the use is
/// reached (#5155).
#[test]
fn a_subscript_runs_where_its_use_is_evaluated() {
    let src = format!(
        "{ROWS}main() uses io =\n\
         \x20 var r = Rows(cells: [1, 2, 3, 4, 5, 6], wide: 2)\n\
         \x20 var n = 0\n\
         \x20 print(next(&n) * 100 + r.cell(n))\n\
         \x20 print(n > 5 and r.cell(next(&n)) > 0)\n\
         \x20 print(if n > 5 then r.cell(9223372036854775807) else n)\n\
         \x20 while r.cell(next(&n)) < 5\n\
         \x20   n += 0\n\
         \x20 print(n)\n\
         \x20 n = 0\n\
         \x20 r.cell(next(&n)) = next(&n) * 10\n\
         \x20 print(r.cells)\n\
         \x20 0\n"
    );
    assert_eq!(run(&src), "103\nFalse\n1\n2\n[1, 2, 3, 4, 10, 6]\n");
}

/// Each use checks the `pre` of a subscript (#5151); another clause is refused.
#[test]
fn a_subscript_checks_its_pre_at_each_use() {
    for (body, want) in [
        ("print(r.cell(-1))", "panic"),
        ("r.cell(-1) = 3", "panic"),
        ("print([0, -1].map(k -> r.cell(k)))", "panic"),
        ("print(r.cells.len() > 9 and r.cell(-1) > 0)", "False\n"),
    ] {
        let src = format!(
            "{ROWS}main() uses io =\n\
             \x20 var r = Rows(cells: [1, 2, 3, 4], wide: 2)\n\
             \x20 {body}\n\
             \x20 0\n"
        );
        let (m, d) = yn(&src);
        assert!(d.iter().all(|d| !d.starts_with('E')), "{d:?}");
        let mut out = Vec::new();
        match yan_interp::run(&m, &mut out) {
            Ok(_) => assert_eq!(String::from_utf8(out).unwrap(), want, "{body}"),
            Err(yan_interp::Stop::Panic(p)) => {
                assert_eq!((p.kind.as_str(), want), ("contract", "panic"), "{body}");
            }
            Err(e) => panic!("{body}: {e:?}"),
        }
    }
}
