use super::*;

fn lower(src: &str) -> (y::Module, Vec<Diagnostic>) {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(
        d.iter().all(|d| d.severity != yan_diag::Severity::Error),
        "{d:?}"
    );
    elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported")
}

#[test]
fn hello_lowers_to_checked_yir() {
    let src = "pub def main() uses io:\n    x = 1 + 2\n    io.print(f\"{x}\")\n";
    let (m, d) = lower(src);
    assert!(d.is_empty(), "{d:?}");
    let checked = yan_check::check("t.yag", src, &m);
    assert!(checked.is_empty(), "{checked:?}");
    let text = yan_core::print(&m);
    assert!(text.contains("add_checked_i64"), "{text}");
}

fn run(src: &str) -> String {
    let (m, d) = lower(src);
    assert!(d.is_empty(), "{d:?}");
    let checked = yan_check::check("t.yag", src, &m);
    assert!(checked.is_empty(), "{checked:?}\n{}", yan_core::print(&m));
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    String::from_utf8(out).expect("utf-8")
}

#[test]
fn an_io_operation_needs_a_grant() {
    assert_eq!(codes("def f() uses none:\n    io.read_all()\n"), ["E301"]);
}

#[test]
fn a_same_named_binding_with_another_trait_cannot_supply_a_grant() {
    let src = "def show_line() uses io:\n    io.print(\"hello\")\n\ndef f() uses Rand as io:\n    show_line()\n";
    assert_eq!(codes(src), ["E301"]);
}

#[test]
fn aliased_std_capability_dispatches_by_trait() {
    // The binding's name can match a different standard capability.
    let src = r#"pub def main() uses Io as rand:
    rand.print("ok")
"#;
    assert_eq!(run(src), "ok\n");
}

#[test]
fn joins_continue_the_block() {
    let src = "class Bad:\n    code: int\n\n\
               def check(x: int) -> int fail Bad:\n    if x < 0:\n        fail Bad(code=x)\n    return x\n\n\
               pub def main() uses io:\n    a = 1 if 2 > 1 else 0\n    b = a > 0 and a < 5\n\
               \x20   c = check(-3) else err -> err.code\n    io.print(f\"{a} {b} {c}\")\n";
    assert_eq!(run(src), "1 True -3\n");
}

#[test]
fn tuple_assignment_reads_before_writing() {
    let src =
        "pub def main() uses io:\n    a, b = 1, 2\n    a, b = b, a\n    io.print(f\"{a} {b}\")\n";
    assert_eq!(run(src), "2 1\n");
}

#[test]
fn generic_calls_dispatch_to_impls() {
    let src = "trait Size:\n    def size(self: Self) -> int: ...\n\nclass Bag:\n    items: list[int]\n\nimpl Size for Bag:\n    def size(self: Bag) -> int:\n        return len(self.items)\n\ndef total[T: Size](xs: list[T]) -> int:\n    n = 0\n    for x in xs:\n        n += x.size()\n    return n\n\ndef first[T](xs: list[T], d: T) -> T:\n    if len(xs) < 1:\n        return d\n    return xs[0].copy()\n\npub def main() uses io:\n    bs = [Bag(items=[1, 2]), Bag(items=[3])]\n    io.print(f\"{total(bs)} {bs[0].size()} {first([5, 6], 0)}\")\n";
    assert_eq!(run(src), "3 2 5\n");
}

#[test]
fn lambdas_capture_and_take_types_from_the_callee() {
    let src = "def twice[T](f: Callable[[T], T], x: T) -> T:\n    return f(f(x))\n\n\
               def total(xs: list[int], f: Callable[[int], int]) -> int:\n    t = 0\n    for x in xs:\n        t += f(x)\n    return t\n\n\
               pub def main() uses io:\n    m = 3\n    a = total([1, 2, 3], lambda v: v * m)\n\
               \x20   add: Callable[[int], Callable[[int], int]] = lambda p: lambda q: p + q\n\
               \x20   inc = add(1)\n    s = twice(lambda w: w + \"!\", \"hi\")\n    io.print(f\"{a} {inc(41)} {s}\")\n";
    assert_eq!(run(src), "18 42 hi!!\n");
}

#[test]
fn unannotated_lambdas_take_types_from_their_first_call() {
    let src = "pub def main() uses io:\n    m = 5\n    k = lambda x, y: x * y + m\n\
               \x20   s = lambda t: t + \"?\"\n    io.print(f\"{k(2, 3)} {k(4, 1)} {s('ok')}\")\n";
    assert_eq!(run(src), "11 9 ok?\n");
}

/// Law 1 (16.5) through the shared raise: Yan Agent to Yan Core and back prints the same text.
fn raised(src: &str) -> String {
    let (y, d) = lower(src);
    assert!(
        d.iter().all(|d| d.severity != yan_diag::Severity::Error),
        "{d:?}"
    );
    let h = yan_hir::raise::raise(&y, &yan_surface::TriviaTable::default(), &StdInfo)
        .expect("raises")
        .module;
    yan_yag::print(&yan_yag::resugar(h).expect("in the Yan Agent subset"))
}

/// `src` through elaboration and raise with the marks elaboration wrote.
fn raised_marked(src: &str) -> (String, Vec<yan_hir::raise::Unused>) {
    let (m, _) = yan_yag::parse("t.yag", src, false);
    let (y, table, d) = elaborate_in("t.yag", src, &m.expect("parses"), Options::default(), None)
        .expect("supported");
    assert!(
        d.iter().all(|d| d.severity != yan_diag::Severity::Error),
        "{d:?}"
    );
    let r = yan_hir::raise::raise(&y, &table, &StdInfo).expect("raises");
    let unused = yan_hir::raise::unconsumed(&table, &r);
    (
        yan_yag::print(&yan_yag::resugar(r.module).expect("in the Yan Agent subset")),
        unused,
    )
}

#[test]
fn keyword_marks_restore_the_written_argument_spelling() {
    // `step` is keyword-capable, and `raise` alone would name it; `start` would print positionally.
    let src = "\
pub def main() uses io:
    io.print(f\"{iter.count(start=5, step=2).take(2).collect()}\")
    io.print(f\"{iter.count(5, 2).take(2).collect()}\")
";
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
}

#[test]
fn constructor_field_marks_restore_positional_and_keyword_fields() {
    let src = "\
class P:
    x: int
    y: int

pub def main() uses io:
    a = P(1, y=2)
    b = P(x=1, y=2)
    io.print(f\"{a.x} {b.y}\")
";
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
}

#[test]
fn raise_restores_loops_fallbacks_and_fstrings() {
    let src = "\
pub def count_words(text: str) -> dict[str, int]:
    counts: dict[str, int] = {}
    for w in text.split(\" \"):
        counts[w.copy()] = (counts.get(w) else 0) + 1
    return counts

pub def main() uses io:
    xs = [1, 2, 3]
    n = 0
    while n < 10:
        n += len(xs)
    for i in range(3):
        io.print(f\"{i}: {n}\")
";
    assert_eq!(raised(src), src);
}

/// A place argument's index atoms are uses: raise folds a single-use temporary into the place
/// and keeps its binding when it is used again (#3629, #3674 review).
#[test]
fn raise_restores_place_arguments_with_computed_indexes() {
    let src = "\
def bump(var n: int):
    n += 1

def index() -> int:
    return 1

pub def main() uses io:
    xs = [1, 2, 3]
    bump(&xs[index()])
    io.print(f\"{xs}\")
";
    assert_eq!(raised(src), src);
}

#[test]
fn raise_restores_a_place_argument_to_a_capability_operation() {
    let src = "\
@capability
trait Touch:
    def touch(self: Self, var n: int): ...

def go(var xs: list[int]) uses Touch as cap:
    cap.touch(&xs[0])
";
    assert_eq!(raised(src), src);
}

#[test]
fn raise_restores_a_place_argument_to_a_trait_method_of_a_builtin_type() {
    let src = "\
trait Touch:
    def touch(self: Self, var n: int): ...

impl Touch for int:
    def touch(self: int, var n: int):
        n += self

pub def main() uses io:
    xs = [1, 2, 3]
    x = 5
    x.touch(&xs[0])
    io.print(f\"{xs}\")
";
    assert_eq!(raised(src), src);
}

/// A local named like the trait method does not stop the place argument raising (#3676).
#[test]
fn raise_restores_a_place_argument_to_a_trait_method_shadowed_by_a_parameter() {
    let src = "\
trait Touch:
    def touch(self: Self, var n: int): ...

impl Touch for int:
    def touch(self: int, var n: int):
        n += self

def go(touch: int, var xs: list[int]):
    touch.touch(&xs[0])
";
    assert_eq!(raised_marked(src).0, src);
}

/// Named arguments written out of parameter order keep their effects' source order: the
/// earlier temporary stays bound rather than fold after the later one (#3675).
#[test]
fn raise_keeps_the_source_order_of_effectful_named_arguments() {
    let src = "\
def h(a: int, b: int) uses io:
    io.print(f\"{a} {b}\")

def index() -> int uses io:
    io.print(\"index\")
    return 1

def other() -> int uses io:
    io.print(\"other\")
    return 5

pub def main() uses io:
    h(b=index(), a=other())
    h(a=other(), b=index())
";
    let (text, _) = raised_marked(src);
    assert!(
        text.contains("    t1 = index()\n    h(a=other(), b=t1)\n    h(a=other(), b=index())\n"),
        "{text}"
    );
}

/// A fold never trades the places of a read and a write of one binding (#4646): the element of
/// a `par` comprehension over a descending `range` stays bound before the counter steps, and a
/// named argument that writes a list stays bound before an argument that reads it.
#[test]
fn raise_keeps_reads_and_writes_of_a_binding_in_order() {
    let src = "\
pub def main() uses io:
    ys = par [i for i in range(10, 0, -3)]
    io.print(f\"{ys}\")
";
    let text = raised(src);
    assert!(
        text.contains("        x1 = i4\n        i4 += -3\n        c2.append(x1)\n"),
        "{text}"
    );
    let src = "\
def f(a: int, b: int) -> int:
    return a * 10 + b

pub def main() uses io:
    zs = [4, 5]
    io.print(f\"{f(b=zs.pop(), a=len(zs))}\")
";
    let text = raised(src);
    assert!(
        text.contains("    t2 = zs.pop()\n    io.print(f\"{f(len(zs), t2)}\")\n"),
        "{text}"
    );
    assert_eq!(run(src), "15\n");
    assert_eq!(run(&text), "15\n", "{text}");
    // A temporary bound after a write folded before it keeps its place: `len(xs)` reads after
    // `xs.pop()` in the f-string, as in the source.
    let src = "\
pub def main() uses io:
    xs = [1, 2, 3]
    io.print(f\"{xs.pop()} {len(xs)}\")
";
    let text = raised(src);
    assert!(
        text.contains("    io.print(f\"{xs.pop()} {len(xs)}\")\n"),
        "{text}"
    );
    assert_eq!(run(&text), "3 2\n", "{text}");
}

/// A fold sees where the temporaries bound after it are printed (#4651): when the fold of a
/// later argument is refused, that argument is bound in place, so an earlier argument that it
/// reads against stays bound before it too.
#[test]
fn raise_keeps_an_argument_before_a_later_one_bound_in_place() {
    let src = "\
def g(a: int, b: int) -> int:
    return a * 10 + b

def k(a: int, b: int) -> int:
    return a * 100 + b

pub def main() uses io:
    xs = [3, 4, 5]
    io.print(f\"{g(xs.pop(), k(b=len(xs), a=xs.pop()))}\")
";
    let text = raised(src);
    assert!(
        text.contains(
            "    t2 = xs.pop()\n    t3 = len(xs)\n    io.print(f\"{g(t2, k(xs.pop(), t3))}\")\n"
        ),
        "{text}"
    );
    assert_eq!(run(src), "452\n");
    assert_eq!(run(&text), "452\n", "{text}");
    // The same for an argument bound in place to keep the order of effects (#3675).
    let src = "\
def g(a: int, b: int) -> int:
    return a * 10 + b

def k(a: int, b: int) -> int:
    return a * 100 + b

def h(xs: list[int]) -> int:
    return len(xs)

def w() -> int uses io:
    io.print(\"w\")
    return 7

pub def main() uses io:
    xs = [3, 4, 5]
    io.print(f\"{g(xs.pop(), k(b=h(xs), a=w()))}\")
";
    let text = raised(src);
    assert!(
        text.contains(
            "    t2 = xs.pop()\n    t3 = h(xs)\n    io.print(f\"{g(t2, k(w(), t3))}\")\n"
        ),
        "{text}"
    );
    assert_eq!(run(src), "w\n752\n");
    assert_eq!(run(&text), "w\n752\n", "{text}");
}

/// Yan Core text raised to Yan Agent.
fn raised_core(src: &str) -> String {
    let (m, d) = yan_core::parse("t.yir", src);
    assert!(d.is_empty(), "{d:?}");
    let h = yan_hir::raise::raise(
        &m.expect("parses"),
        &yan_surface::TriviaTable::default(),
        &StdInfo,
    )
    .expect("raises")
    .module;
    yan_yag::print(&yan_yag::resugar(h).expect("in the Yan Agent subset"))
}

/// The same through a temporary folded into another (#4646): `_t2` reads `x` through `_t1`, so
/// it stays bound before `x` is assigned; `_t4` reads `xs` and stays bound before the `inout`
/// append.
#[test]
fn raise_keeps_a_read_through_a_folded_temporary_before_a_write() {
    let text = raised_core(
        "module t

fn main(cap io: Io) -> Unit {
    var x: i64 = 1
    let _t1: i64 = x
    let _t2: i64 = add_checked_i64(let _t1, let 10)
    x = 5
    let _t3: Str = std.fmt.show[i64](let _t2)
    std.io.print(cap io, let _t3)
    var xs: List[i64] = std.list.new[i64]()
    let _t4: i64 = std.list.len[i64](let xs)
    std.list.append[i64](inout xs, sink x)
    let _t5: Str = std.fmt.show[i64](let _t4)
    std.io.print(cap io, let _t5)
    ret ()
}
",
    );
    assert!(text.contains("    t2 = x + 10\n    x = 5\n"), "{text}");
    assert!(
        text.contains("    t4 = len(xs)\n    xs.append(x)\n"),
        "{text}"
    );
    assert_eq!(run(&text.replace("def main", "pub def main")), "11\n0\n");
}

#[test]
fn question_mark_needs_a_function_that_can_fail() {
    let g = "def g() -> int fail str:\n    fail \"x\"\n\n";
    let (_, d) = lower(&format!("{g}def f() -> int:\n    return g()?\n"));
    assert_eq!(
        d.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        ["E310"]
    );
    let (_, d) = lower(&format!("{g}def f() -> int fail str:\n    return g()?\n"));
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn a_reified_failure_of_another_type_is_one_e201() {
    let src = "class A:\n    pass\n\nclass B:\n    pass\n\ndef f() -> int fail A:\n    fail A()\n\n\
               def main() -> None:\n    r: Result[int, A | B] = f()\n";
    let (_, d) = lower(src);
    let got: Vec<_> = d.iter().map(|d| (d.code.as_str(), d.span.line)).collect();
    assert_eq!(got, [("E201", 11)], "{d:?}");
}

#[test]
fn unsupported_construct_is_e017_and_the_next_item_is_checked() {
    let src = "def a() -> int:\n    s = _\n    return 1\n\ndef b() -> int:\n    return missing\n";
    let (_, d) = lower(src);
    let got: Vec<_> = d
        .iter()
        .map(|d| (d.code.as_str(), d.span.line, d.span.col, d.item.as_str()))
        .collect();
    assert_eq!(got, [("E017", 2, 9, "a"), ("E200", 6, 12, "b")], "{d:?}");
}

#[test]
fn a_value_function_must_not_fall_off_its_end() {
    let codes = |src: &str| {
        let (_, d) = lower(src);
        d.into_iter().map(|d| d.code).collect::<Vec<_>>()
    };
    let src = "def f(x: int) -> int:\n    if x > 0:\n        return 1\n";
    assert_eq!(codes(src), ["E201"]);
    let ok = "def f(x: int) -> int:\n    if x > 0:\n        return 1\n    else:\n        return 0\n\n\
              def g(x: int) -> int:\n    while True:\n        x += 1\n        if x > 9:\n            return x\n";
    assert!(codes(ok).is_empty());
}

#[test]
fn a_misspelt_use_reports_only_the_unresolved_name() {
    let (_, d) = lower("def f(count: int) -> int:\n    return cout + 1\n");
    assert_eq!(
        d.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        ["E200"]
    );
}

#[test]
fn an_error_inside_a_generic_call_is_reported_once() {
    // The element type is an error already reported; the call's result is an error, not `T`.
    let bad = "ys = [int(m, 2) for m in xs]";
    for body in [
        "return max(ys)",
        "return ys.iter().max_nonempty()",
        "return ys.iter().min() else 0",
    ] {
        let src = format!("def f(xs: list[float]) -> int:\n    {bad}\n    {body}\n");
        assert_eq!(codes(&src), ["E202"], "{body}");
    }
    assert_eq!(codes("def f() -> int:\n    return max(nope)\n"), ["E200"]);
    // A later argument of a real type still decides the parameter.
    let src =
        "def k[T](a: T, b: T) -> T:\n    return a\n\ndef f() -> int:\n    return k(nope, 3.5)\n";
    let errors: Vec<_> = codes(src)
        .into_iter()
        .filter(|c| c.starts_with('E'))
        .collect();
    assert_eq!(errors, ["E200", "E201"]);
}

#[test]
fn messages_name_the_real_problem() {
    let (_, d) = lower("def f() -> int:\n    y = 2\n    return 1\n");
    assert!(
        d[0].message
            .ends_with("remove it or write `_` in its place"),
        "{d:?}"
    );
    let (_, d) = lower("def f(d: dict[str, int]) -> int:\n    return d.get(\"a\") + 1\n");
    assert!(d[0].message.contains("may be `None`"), "{d:?}");
    // #3201: a list method on an `iter` N37 does not collect says to collect it first.
    let (_, d) = lower("def f(s: str) -> str:\n    s.chars().sort()\n    return s\n");
    assert_eq!(d[0].code, "E203", "{d:?}");
    assert!(
        d[0].message.contains("`.collect()` it to a list first"),
        "{d:?}"
    );
}

#[test]
fn a_literal_argument_binds_a_type_parameter() {
    let src = "def first[T](xs: list[T]) -> T | None:\n    return xs.get(0)\n\n\
               pub def main() uses io:\n    s = first([\"a\"]) else \"z\"\n    n = first([1]) else 0\n\
               \x20   io.print(f\"{s} {n + 1}\")\n";
    assert_eq!(run(src), "a 2\n");
}

#[test]
fn lenient_methods_and_string_loops_run() {
    let src = "\
class Word:
    text: str

    def count(self, x: char) -> int:
        n = 0
        for c in self.text:
            if c == x:
                n += 1
        return n

pub def main() uses io:
    w = Word(\"hehh\")
    io.print(str(w.count(c'h')))
";
    let (m, d) = lower(src);
    let codes: Vec<_> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["N21"]);
    let checked = yan_check::check("t.yag", src, &m);
    assert!(checked.is_empty(), "{checked:?}");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(String::from_utf8(out).unwrap(), "3\n");
}

#[test]
fn a_failed_assert_reports_its_line_and_sides() {
    let src = "pub def main():\n    x = 1 + 1\n    assert x == 3\n";
    let (m, _) = lower(src);
    let r = yan_interp::run(&m, &mut Vec::new());
    let Err(yan_interp::Stop::Panic(p)) = r else {
        panic!("expected a panic")
    };
    assert_eq!(
        (p.kind.as_str(), p.message.as_str()),
        ("assert", "line 3: left is 2, right is 3")
    );
}

#[test]
fn str_advice_names_the_receiver() {
    let src = "def first(name: str) -> str:\n    return name[0]\n";
    let (m, _) = yan_yag::parse("t.yag", src, true);
    let strict = Options {
        strict: true,
        ..Options::default()
    };
    let (_, d) = elaborate("t.yag", src, &m.expect("parses"), strict).expect("supported");
    assert_eq!(
        d[0].message,
        "`str` has no integer indexing; use `name.char_at(i)`, which walks the string (O(n)), or index by a `StrIndex`",
        "{d:?}"
    );
}

/// `len(it)` on an `iter` parameter is E203, as `it.len()` is (#3644).
#[test]
fn len_of_an_iter_parameter_is_e203() {
    for body in ["len(it)", "it.len()"] {
        let (_, d) = lower(&format!(
            "def f(it: iter[int]) -> int:\n    return {body}\n"
        ));
        assert_eq!(d.len(), 1, "{body}: {d:?}");
        assert_eq!(d[0].code, "E203", "{body}: {d:?}");
        assert!(
            d[0].message.contains("`.count()` consumes it"),
            "{body}: {d:?}"
        );
    }
}

/// A strict slice of a `str` by `int` names what can be sliced, not `chars()`, a single-pass
/// iterator (#3404).
#[test]
fn str_slice_advice_names_what_can_be_sliced() {
    let src = "def mid(name: str) -> str:\n    return name[1:3]\n";
    let (m, _) = yan_yag::parse("t.yag", src, true);
    let strict = Options {
        strict: true,
        ..Options::default()
    };
    let (_, d) = elaborate("t.yag", src, &m.expect("parses"), strict).expect("supported");
    assert_eq!(
        d[0].message,
        "a `str` has no slice by `int`; slice by `StrIndex` ends, or slice the list `name.chars().collect()`",
        "{d:?}"
    );
}

#[test]
fn strict_view_slice_step_is_e201() {
    let src = "def f(v: StrView) -> StrView:\n    return v[::2]\n";
    let (m, _) = yan_yag::parse("t.yag", src, true);
    let strict = Options {
        strict: true,
        ..Options::default()
    };
    let (_, d) = elaborate("t.yag", src, &m.expect("parses"), strict).expect("supported");
    let codes: Vec<_> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["E201"], "{d:?}");
}

#[test]
fn strict_conditional_index_with_an_optional_arm_is_only_e201() {
    let src = "\
def key(s: str, c: bool) -> str:
    return s[s.find(\"a\") if c else 0:]

def end(s: str, c: bool) -> str:
    return s[:0 if c else s.find(\"a\")]

def char(s: str, c: bool) -> str:
    return s[s.find(\"a\") if c else 0]
";
    let (m, _) = yan_yag::parse("t.yag", src, true);
    let strict = Options {
        strict: true,
        ..Options::default()
    };
    let (_, d) = elaborate("t.yag", src, &m.expect("parses"), strict).expect("supported");
    let codes: Vec<_> = d.iter().map(|d| (d.code.as_str(), d.span.line)).collect();
    assert_eq!(codes, [("E201", 2), ("E201", 5), ("E201", 8)], "{d:?}");
}

#[test]
fn yn_spells_types_its_own_way() {
    let t = Ty::Fn(
        crate::ty::FnKind::default(),
        vec![Ty::Dict(Box::new(Ty::Str), Box::new(Ty::Int))],
        Box::new(Ty::Option(Box::new(Ty::List(Box::new(Ty::BigInt))))),
        None,
        None,
    );
    assert_eq!(t.yn(), "(Map[str, int]) -> List[BigInt]?");
    assert_eq!(
        t.to_string(),
        "Callable[[dict[str, int]], list[bigint] | None]"
    );
    assert_eq!(Ty::Unit.yn(), "()");
}

/// A callable type that writes `fail` prints it on both surfaces, and a function value fits one
/// whose `fail` admits each member it raises: the failure is covariant, as a result is (R1339).
#[test]
fn failing_callable_types_print_and_fit() {
    let f = |fail: Option<Ty>| {
        Ty::Fn(
            crate::ty::FnKind::default(),
            vec![Ty::Int],
            Box::new(Ty::Int),
            fail.map(Box::new),
            None,
        )
    };
    let bad = Ty::Data("Bad".into());
    let worse = Ty::Data("Worse".into());
    let both = Ty::Union(vec![bad.clone(), worse.clone()]);
    assert_eq!(
        f(Some(bad.clone())).to_string(),
        "Callable[[int], int, fail(Bad)]"
    );
    assert_eq!(f(Some(both.clone())).yn(), "(int) -> int fail Bad | Worse");
    assert!(f(None).fits(&f(Some(bad.clone()))));
    assert!(f(Some(bad.clone())).fits(&f(Some(both.clone()))));
    assert!(!f(Some(both)).fits(&f(Some(bad.clone()))));
    assert!(!f(Some(worse)).fits(&f(Some(bad.clone()))));
    assert!(!f(Some(bad)).fits(&f(None)));
}

#[test]
fn unknown_names_carry_near_names_as_maybe_fixes() {
    let src = "class P:\n    name: str\n\ndef f(p: P, count: int) -> str:\n    _ = cout\n    return p.nmae\n";
    let (_, d) = lower(src);
    let fixes: Vec<_> = d
        .iter()
        .filter(|d| d.code == "E200" || d.code == "E203")
        .map(|d| {
            (
                d.code.as_str(),
                d.fixes[0]["edits"][0]["text"].as_str().unwrap_or(""),
            )
        })
        .collect();
    assert_eq!(fixes, [("E200", "count"), ("E203", "name")], "{d:?}");
}

#[test]
fn second_sites_are_labels() {
    let src = "def f() -> int:\n    return 1\n\ndef f() -> int:\n    return 2\n\n\
               def g(xs: list[int]) -> list[int]:\n    ys = xs\n    return xs\n";
    let (_, d) = lower(src);
    let labels: Vec<_> = d
        .iter()
        .flat_map(|d| {
            d.labels
                .iter()
                .map(|l| (d.code.as_str(), l.text.as_str(), l.span.line))
        })
        .collect();
    assert_eq!(
        labels,
        [("E250", "first defined", 1), ("E413", "used again", 9)],
        "{d:?}"
    );
}

/// Applies every fix's single edit to `src`, last edit first so earlier spans stay valid.
fn apply_fixes(src: &str, d: &[Diagnostic]) -> String {
    let mut lines: Vec<String> = src.lines().map(str::to_owned).collect();
    let mut edits: Vec<_> = d
        .iter()
        .flat_map(|d| &d.fixes)
        .map(|f| &f["edits"][0])
        .collect();
    edits.sort_by_key(|e| (e["span"]["line"].as_u64(), e["span"]["col"].as_u64()));
    for e in edits.into_iter().rev() {
        let line = &mut lines[e["span"]["line"].as_u64().unwrap() as usize - 1];
        let from = e["span"]["col"].as_u64().unwrap() as usize - 1;
        let to = e["span"]["end_col"].as_u64().unwrap() as usize - 1;
        assert_eq!(&line[from..to], e["search"].as_str().unwrap());
        line.replace_range(from..to, e["text"].as_str().unwrap());
    }
    lines.join("\n") + "\n"
}

#[test]
fn mechanical_fixes_remove_their_diagnostics() {
    let src = "def bump(var n: int) -> None:\n    n += 1\n\n\
               def show(n: int) -> int:\n    return n\n\n\
               def keep(xs: list[int]) -> list[int]:\n    return xs\n\n\
               def f() -> int:\n    a = 1\n    bump(a)\n    b = show(&a)\n    c: int = 2\n    unused = 3\n\
               \x20   xs = [1]\n    ys = xs\n    return a + b + c + len(xs) + len(ys)\n";
    let (_, d) = lower(src);
    let mut codes: Vec<_> = d.iter().map(|d| d.code.as_str()).collect();
    codes.sort();
    assert_eq!(codes, ["E404", "E405", "E413", "W812", "W823"], "{d:?}");
    let fixed = apply_fixes(src, &d);
    let (_, d) = lower(&fixed);
    assert!(d.is_empty(), "{fixed}\n{d:?}");
}

#[test]
fn a_name_a_lambda_binds_inside_itself_is_not_a_capture() {
    // The comprehension binds `x`, so the returned lambda captures no `var` (#3482).
    let src = "\
def mk() -> Callable[[int], int]:
    x = 1
    x = 2
    return lambda i: sum([x for x in [i]])

pub def main() uses io:
    f = mk()
    print(f(5) + mk()(1))
";
    assert_eq!(run(src), "6\n");
    // Reading the outer `x` is still a capture of a reassigned local.
    let (_, d) = lower(&src.replace("[x for x in [i]]", "[x + y for y in [i]]"));
    assert_eq!(
        d.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        ["E406"],
        "{d:?}"
    );
}

#[test]
fn a_lambda_made_at_its_first_call_keeps_its_definitions_bindings() {
    // `g` is lowered where it is first called; there the comprehension's `x` would be captured
    // in place of the outer one (#3953).
    let src = |at: &str| {
        format!("pub def main() uses io:\n    x = 1\n    g = lambda: x + 1\n    print({at})\n")
    };
    assert_eq!(run(&src("g() + g()")), "4\n");
    assert_eq!(e_codes(&src("sum([g() for x in [5]])")), ["E017"]);
    assert_eq!(run(&src("sum([g() for y in [5]])")), "2\n");
}

#[test]
fn the_unwrap_fix_wraps_a_whole_call_operand() {
    // A call's span is its callee's name; the fix must cover its arguments too (#3401).
    let src =
        "def g(n: int) -> int | None:\n    return n\n\ndef h() -> int:\n    return g(0) + 1\n";
    let (_, d) = lower(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].code, "E201");
    assert_eq!(d[0].fixes[0]["edits"][0]["text"], "(g(0) else 0)");
    let (_, d) = lower(&apply_fixes(src, &d));
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn unhandled_failure_in_a_total_function_gets_the_default_template() {
    let src = "def parse(s: str) -> int fail str:\n    if s == \"\":\n        fail \"empty\"\n    return 1\n\n\
               def a(s: str) -> int:\n    x = parse(s)\n    return x + 1\n";
    let (_, d) = lower(src);
    let codes: Vec<_> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["E315"], "{d:?}");
    assert_eq!(d[0].fixes.len(), 1, "{d:?}");
    assert_eq!(d[0].fixes[0]["applicability"], "template");
    assert_eq!(d[0].fixes[0]["edits"][0]["text"], "parse(s) else ...");
}

#[test]
fn unhandled_failure_in_a_failing_function_gets_the_question_mark_fix() {
    let src = "def parse(s: str) -> int fail str:\n    if s == \"\":\n        fail \"empty\"\n    return 1\n\n\
               def a(s: str) -> int fail str:\n    x = parse(s)\n    return x + 1\n";
    let (_, d) = lower(src);
    let codes: Vec<_> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["E315"], "{d:?}");
    let fixed = apply_fixes(src, &d);
    assert!(fixed.contains("x = parse(s)?"), "{fixed}");
    let (_, d) = lower(&fixed);
    assert!(d.is_empty(), "{fixed}\n{d:?}");
}

#[test]
fn early_return_guards_prove_indices() {
    let guarded = "\
def first(xs: list[int]) -> int:
    if len(xs) == 0:
        return 0
    return xs[0]

def last(xs: list[int]) -> int:
    if not xs:
        return 0
    return xs[len(xs) - 1]

def inner(xs: list[int], i: int) -> int:
    if i != 0 and i >= 0 and i < len(xs):
        return xs[i - 1]
    return 0
";
    assert_eq!(codes(guarded), ["N15"]);
    let open =
        "def f(xs: list[int]) -> int:\n    if len(xs) == 1:\n        return 0\n    return xs[0]\n";
    assert_eq!(codes(open), ["W820"]);
}

#[test]
fn binary_search_and_counting_loops_prove_indices() {
    let proven = "\
def find(xs: list[int], t: int) -> int:
    lo = 0
    hi = len(xs) - 1
    while lo <= hi:
        mid = (lo + hi) // 2
        if xs[mid] == t:
            return mid
        elif xs[mid] < t:
            lo = mid + 1
        else:
            hi = mid - 1
    return -1

def total(xs: list[int]) -> int:
    t = 0
    i = 0
    while i < len(xs):
        t += xs[i]
        i += 1
    return t
";
    assert!(codes(proven).is_empty(), "{:?}", codes(proven));
    let off_by_one = "\
def f(xs: list[int]) -> int:
    lo = 0
    hi = len(xs)
    while lo <= hi:
        mid = (lo + hi) // 2
        if xs[mid] > 0:
            return mid
        lo = mid + 1
    return -1
";
    assert_eq!(codes(off_by_one), ["W820"]);
}

#[test]
fn a_var_method_on_a_field_or_element_is_stored_back() {
    let src = [
        "class Q:",
        "    items: list[int]",
        "",
        "pub def main() uses io:",
        "    q = Q(items=[1])",
        "    xss = [[1], [2]]",
        "    d: dict[str, list[int]] = {\"a\": [1]}",
        "    q.items.append(3)",
        "    xss[1].append(4)",
        "    a = [0]",
        "    if \"a\" in d:",
        "        d[\"a\"].append(2)",
        "        a = d[\"a\"]",
        "    io.print(f\"{q.items} {xss} {a}\")",
        "",
    ]
    .join("\n");
    assert_eq!(run(&src), "[1, 3] [[1], [2, 4]] [1, 2]\n");
}

#[test]
fn a_dict_element_is_stored_under_the_key_it_was_read_with() {
    // The call writes the key after `d[k]` read it; the element goes back where it came from
    // (R1449, #3838): a str key, an int key, a tuple key lent by component and a key written
    // in a conditional argument.
    let src = [
        "def change(var k: str) -> int:",
        "    k = k + \"b\"",
        "    return 1",
        "",
        "def bump(var i: int) -> int:",
        "    i = i + 5",
        "    return 1",
        "",
        "pub def main() uses io:",
        "    key = \"a\"",
        "    d: dict[str, list[int]] = {\"a\": [0]}",
        "    if key in d:",
        "        d[key].append(change(&key))",
        "    i = 0",
        "    e: dict[int, list[int]] = {0: [0]}",
        "    if i in e:",
        "        e[i].append(bump(&i))",
        "    t = (0, 0)",
        "    g: dict[tuple[int, int], list[int]] = {(0, 0): [0]}",
        "    if t in g:",
        "        g[t].append(bump(&t[0]))",
        "    j = 0",
        "    h: dict[int, list[int]] = {0: [0]}",
        "    if j in h:",
        "        h[j].append(bump(&j) if len(h) > 0 else 2)",
        "    io.print(f\"{key} {d} {i} {e} {t} {g} {j} {h}\")",
        "",
    ]
    .join("\n");
    assert_eq!(
        run(&src),
        "ab {'a': [0, 1]} 5 {0: [0, 1]} (5, 0) {(0, 0): [0, 1]} 5 {0: [0, 1]}\n"
    );
}

#[test]
fn upper_and_lower_take_a_char() {
    let src = "def both(s: str) -> str:\n    out = \"\"\n    for c in s.chars():\n\
        \x20       out += c.upper() + c.lower()\n    return out\n\n\
        pub def main() uses io:\n    io.print(both(\"aB\"))\n";
    assert_eq!(run(src), "AaBb\n");
}

#[test]
fn sum_any_and_all_take_lists_and_comprehensions() {
    let src = "pub def main() uses io:\n    xs = [1, 2, 3]\n\
        \x20   io.print(f\"{sum(x * 2 for x in xs)} {sum(xs)} {all(x > 0 for x in xs)} {any(x > 5 for x in xs)}\")\n";
    assert_eq!(run(src), "12 6 True False\n");
}

#[test]
fn a_call_result_can_be_called() {
    let src = "def inc(x: int) -> int:\n    return x + 1\n\n\
        def pick() -> Callable[[int], int]:\n    return inc\n\n\
        pub def main() uses io:\n    fs = [inc]\n    io.print(f\"{pick()(1)}{fs[0](5)}\")\n";
    assert_eq!(run(src), "26\n");
}

#[test]
fn post_names_resolve_in_a_hole_body() {
    let codes = |src: &str| {
        lower(src)
            .1
            .iter()
            .filter(|d| d.severity == yan_diag::Severity::Error)
            .map(|d| d.code.clone())
            .collect::<Vec<_>>()
    };
    let head = "def f(n: int) -> int:\n    \"\"\"Doc.\"\"\"\n";
    assert_eq!(
        codes(&format!("{head}    post result >= 0\n    ...\n")),
        ["E200"]
    );
    assert!(codes(&format!("{head}    post out >= n\n    ...\n")).is_empty());
}

#[test]
fn a_method_with_no_loaded_signature_does_not_panic() {
    let src = "def f(xss: list[list[int]]) -> int:\n    \"\"\"Doc.\"\"\"\n    post out == xss.map(lambda xs: xs.len()).sum()\n    ...\n";
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(
        d.iter().all(|d| d.severity != yan_diag::Severity::Error),
        "{d:?}"
    );
    let _ = elaborate("t.yag", src, &m.expect("parses"), Options::default());
}

#[test]
fn a_method_on_a_literal_lowers() {
    let src = "pub def main() uses io:\n    io.print(\"-\".join([\"a\", \"b\"]))\n";
    assert_eq!(run(src), "a-b\n");
}

#[test]
fn consumption_is_written() {
    let src = "def f(xs: list[int], c: bool) -> list[int] uses io:\n    ys = xs\n    if c:\n        return ys\n\
               \x20   zs = [1]\n    ws = zs\n    a, b = ws, [2]\n    a, b = b, a\n    for i in range(2):\n        v = a.copy()\n        io.print(f\"{len(v)}\")\n\
               \x20   return b\n\n\
               pub def main() uses io:\n    io.print(f\"{len(f([3], False))}\")\n";
    let text = yan_core::print(&lower(src).0);
    for line in [
        "let ys: List[i64] = copy xs",
        "let ws: List[i64] = move zs",
        "let _t5: List[i64] = move b",
        "let _t6: List[i64] = move a",
        "let v: List[i64] = copy a",
    ] {
        assert!(text.contains(line), "{line}\n{text}");
    }
    assert_eq!(run(src), "1\n1\n1\n");
}

#[test]
fn a_loop_that_returns_after_the_read_moves() {
    let src = "def f() -> int:\n    zs = [1]\n    for i in range(2):\n        ws = zs\n        return len(ws)\n    return 0\n\n\
               pub def main() uses io:\n    io.print(f\"{f()}\")\n";
    let text = yan_core::print(&lower(src).0);
    assert!(text.contains("let ws: List[i64] = move zs"), "{text}");
    assert_eq!(run(src), "1\n");
}

#[test]
fn print_takes_any_show_value() {
    let src = "pub def main() uses io:\n    print(42)\n    print([1, 2])\n    print(\"hi\")\n";
    assert_eq!(run(src), "42\n[1, 2]\nhi\n");
}

#[test]
fn exact_int_literals_type_as_floats() {
    let src = "def half(x: float) -> float:\n    return x / 2\n\n\
               pub def main() uses io:\n    x = 1.5 * 2\n    y = 2 * x\n\
               \x20   io.print(f\"{x} {y} {half(3)} {x ** 2} {2.0 ** -1} {x == 3}\")\n";
    assert_eq!(run(src), "3.0 6.0 1.5 9.0 0.5 True\n");
    let (_, d) = lower("pub def main() uses io:\n    x = 9007199254740993 * 1.0\n    print(x)\n");
    assert_eq!(
        d.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        ["E201"]
    );
}

#[test]
fn python_idioms_min_max_sorted_repetition() {
    let src = "pub def main() uses io:\n    xs = [3, 1, 2]\n    e: list[int] = []\n\
               \x20   ws = [[1, 1], [2], [3, 3]]\n\
               \x20   io.print(f\"{max(xs)} {min(xs, key=lambda x: -x)} {max(e, default=0)} {max(4, 5)}\")\n\
               \x20   io.print(f\"{sorted(ws, key=len, reverse=True)} {sorted(xs, reverse=True)}\")\n\
               \x20   ws.sort(key=len)\n    d = \"-\"\n    z = \"x\"\n\
               \x20   io.print(f\"{ws} {d * 3} {2 * [0]} {z * -1}|\")\n";
    assert_eq!(
        run(src),
        "3 3 0 5\n[[1, 1], [3, 3], [2]] [3, 2, 1]\n[[2], [1, 1], [3, 3]] --- [0, 0] |\n"
    );
}

#[test]
fn union_aliases_expand_after_fail() {
    let src = "class FsError:\n    msg: str\n\nclass Timeout:\n    secs: int\n\n\
               type IoErr = FsError | Timeout\n\n\
               def f(n: int) -> int fail IoErr:\n    if n > 0:\n        fail Timeout(secs=n)\n    return n\n\n\
               def g(n: int) -> int fail IoErr | FsError:\n    return f(n)?\n\n\
               pub def main() uses io:\n    r: Result[int, IoErr] = g(1)\n    io.print(f\"{r.is_ok()} {g(0) else 7}\")\n";
    assert_eq!(run(src), "False 0\n");
}

#[test]
fn nested_def_without_captures_is_lifted() {
    let src = "def helper() -> int:\n    return 1\n\n\
               pub def main() uses io:\n    def sq(x: int) -> int:\n        return x * x\n\
               \x20   def helper(s: str) -> str:\n        return s + \"!\"\n\
               \x20   s = \"a\"\n    io.print(f\"{sq(3)} {helper(s)} {other()}\")\n\n\
               def other() -> int:\n    return helper()\n";
    assert_eq!(run(src), "9 a! 1\n");
    let (_, d) = yan_yag::parse(
        "t.yag",
        "def f(n: int) -> int:\n    def g() -> int:\n        return n\n    return g()\n",
        false,
    );
    assert_eq!(
        d.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        ["E100"]
    );
}

#[test]
fn exclusive_returning_branches_share_one_use() {
    let src = "type Tree = Leaf() | Node(left: Tree, key: int, right: Tree)\n\n\
               def insert(t: Tree, x: int) -> Tree:\n    decreases t\n    match t:\n\
               \x20       case Leaf():\n            return Node(left=Leaf(), key=x, right=Leaf())\n\
               \x20       case Node(l, k, r):\n            if x < k:\n\
               \x20               return Node(left=insert(l, x), key=k, right=r)\n\
               \x20           if x > k:\n                return Node(left=l, key=k, right=insert(r, x))\n\
               \x20           return Node(left=l, key=k, right=r)\n";
    let (_, d) = lower(src);
    assert!(d.iter().all(|d| d.code != "E413"), "{d:?}");
}

#[test]
fn reassignment_ends_a_moved_name() {
    let src = "def f(n: int) -> int:\n    xs = [0]\n    for i in range(n):\n        ys = xs\n        xs = [i]\n        print(len(ys))\n    return len(xs)\n\n\
               def g(n: int) -> int:\n    xs = [0]\n    ys = xs\n    if n > 0:\n        xs = [n]\n    return len(xs) + len(ys)\n";
    let (_, d) = lower(src);
    let e413: Vec<_> = d
        .iter()
        .filter(|d| d.code == "E413")
        .map(|d| d.span.line)
        .collect();
    assert_eq!(e413, [11], "{d:?}");
}

#[test]
fn std_functions_called_only_in_a_contract_are_lowered() {
    let src = "def below(n: int) -> list[int]:\n    post all(p < n for p in out)\n    return list(range(n))\n\n\
               pub def main() uses io:\n    io.print(f\"{below(3)}\")\n";
    assert_eq!(run(src), "[0, 1, 2]\n");
}

#[test]
fn a_cancel_scope_needs_timeout_in_the_fail_type() {
    let body = "uses time:\n    with timeout(1 * s):\n        pass\n    return 0\n";
    let codes = |fail: &str| {
        let (_, d) = lower(&format!(
            "class Timeout:\n    pass\n\ndef f() -> int{fail} {body}"
        ));
        d.into_iter().map(|d| d.code).collect::<Vec<_>>()
    };
    assert_eq!(codes(""), ["E310"]);
    // The module's own `Timeout` is not std's, which the scope fails with (R1274, #4125).
    assert_eq!(codes(" fail Timeout"), ["E310"]);
    assert!(codes(" fail error.Timeout").is_empty());
}

#[test]
fn channels_run_and_their_waits_time_out() {
    let src = "def pair() -> int fail Cancelled | Timeout:\n    tx, rx = Channel[int](2)\n    tx.send(1)?\n    tx.send(2)?\n    a = rx.recv()? else 0\n    b = rx.recv()? else 0\n    return a + b\n\n\
               def empty() -> int fail Cancelled | Timeout uses time:\n    tx, rx = Channel[int](1)\n    with timeout(5 * ms):\n        return rx.recv()? else 0\n    tx.send(0)?\n    return 0\n\n\
               def full() -> int fail Cancelled | Timeout uses time:\n    tx, _ = Channel[int](1)\n    with timeout(5 * ms):\n        tx.send(1)?\n        tx.send(2)?\n    return 0\n\n\
               pub def main() uses io, time:\n    p = pair() else _ -> -1\n    e = empty() else _ -> -1\n    f = full() else _ -> -1\n    io.print(f\"{p} {e} {f}\")\n";
    assert_eq!(run(src), "3 -1 -1\n");
}

#[cfg(unix)]
#[test]
fn a_deadline_stops_a_host_process() {
    let src = "def slow() -> int fail ProcError | Timeout uses proc, time:\n    with timeout(50 * ms):\n        _ = proc.run(Command(\"sleep\").arg(\"5\"))?\n        return 1\n    return 0\n\n\
               pub def main() uses io, proc, time:\n    n = slow() else _ -> -1\n    io.print(f\"{n}\")\n";
    let t = std::time::Instant::now();
    assert_eq!(run(src), "-1\n");
    assert!(t.elapsed() < std::time::Duration::from_secs(2));
}

#[test]
fn annotation_marks_restore_written_and_omitted_binding_types() {
    let src = "\
pub def main() uses io:
    a: int = 1
    b = 2
    xs: list[int] = []
    ys = []
    ys.append(a)
    io.print(f\"{a} {b} {xs} {ys}\")
";
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
}

#[test]
fn call_marks_restore_method_and_function_spellings() {
    let src = "\
pub def main() uses io:
    xs = [1, 2]
    s = \"ab\"
    io.print(f\"{len(xs)} {xs.len()} {len(s)} {s.char_count()}\")
";
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
}

#[test]
fn pre_marks_restore_contracts_from_asserts() {
    let src = "\
def half(x: int) -> int:
    pre x % 2 == 0
    return x // 2

pub def main() uses io:
    io.print(f\"{half(4)}\")
";
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
}

/// A `pre` or `post` of more than one operation lowers to a call of a helper and raises back
/// to the clause as written, `out` and `old(xs)` included (#3518).
#[test]
fn clauses_through_helpers_raise_as_written() {
    let src = "\
def first(xs: list[int]) -> int:
    pre len(xs) > 0 and xs[0] >= 0
    post out == xs[0]
    return xs[0]

def grow(var xs: list[int]):
    post len(xs) == len(old(xs)) + 1
    xs.append(1)

pub def main() uses io:
    ys = [1]
    grow(&ys)
    io.print(f\"{first(ys)}\")
";
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
}

#[test]
fn literal_spellings_restore_non_decimal_integers() {
    let src = "\
pub def main() uses io:
    io.print(f\"{bytes.from_list([0xfb, 0b11, 1_0])}\")
    x = 0o17
    io.print(f\"{x}\")
";
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
}

#[test]
fn decorator_marks_restore_derive_and_prove() {
    let src = "\
@@prove

@derive(Eq, Hash)
class P:
    x: int

pub def main() uses io:
    io.print(\"hi\")
";
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
}

#[test]
fn post_marks_restore_contracts_and_out() {
    let src = "\
def f(x: int) -> int:
    post out > x
    return x + 1

def g(x: int, lo: int) -> int:
    post out >= lo
    if x < lo:
        return lo
    return x

def h(x: int) -> int:
    post out >= 0
    return 5

pub def main() uses io:
    io.print(f\"{f(1)} {g(0, 2)} {h(1)}\")
";
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
}

/// The codes of elaboration, then those of the loan analysis that follows it (RFC 0191 D5.1).
fn codes(src: &str) -> Vec<String> {
    let (m, d) = lower(src);
    let loans: Vec<String> = yan_check::check_after("t.yag", src, &m, false, &d)
        .into_iter()
        .map(|d| d.code)
        .filter(|c| ["E402", "E406", "E414"].contains(&c.as_str()))
        .collect();
    d.into_iter().map(|d| d.code).chain(loans).collect()
}

#[test]
fn derive_wire_accepts_nested_records_and_sums() {
    let src = "\
@derive(Wire)
class P:
    x: int
    tags: list[str]
    next: P | None

@derive(Wire)
type Shape = Dot(at: P) | Poly(pts: list[P], names: dict[str, float]) | Empty()

pub def main() uses io:
    io.print(\"hi\")
";
    assert_eq!(codes(src), Vec::<String>::new());
}

#[test]
fn derive_rejects_fields_that_do_not_implement_the_trait() {
    let src = "\
class Plain:
    n: int

@derive(Wire)
class A:
    f: Callable[[int], int]

@derive(Wire)
class B:
    p: Plain

@derive(Eq)
class C:
    p: Plain

@derive(Hash)
class D:
    x: float

pub def main() uses io:
    io.print(\"hi\")
";
    assert_eq!(codes(src), ["E282", "E282", "E282", "E282"]);
}

#[test]
fn derive_wire_capability_field_adds_a_note() {
    let src = "\
@derive(Wire)
class A:
    c: Io

pub def main() uses io:
    io.print(\"hi\")
";
    let d = lower(src).1;
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].code, "E282");
    assert_eq!(d[0].notes, ["capabilities are never `Wire` (17.4)"]);
}

#[test]
fn nested_optional_levels_are_not_added_inside_containers() {
    let src = "type M = int | None\n\ndef f(xs: list[int | None]) -> int:\n    ys: list[M | None] = xs\n    return len(ys)\n";
    assert!(codes(src).contains(&"E201".to_string()));
    let ok = "type M = int | None\n\ndef f(x: int | None) -> int:\n    y: M | None = x\n    if y is None:\n        return 0\n    return 1\n";
    assert!(!codes(ok).contains(&"E201".to_string()));
}

#[test]
fn deny_promotes_lint_and_checks_codes() {
    let body =
        "def f(xs: list[int]) -> int:\n    if len(xs) == 1:\n        return 0\n    return xs[0]\n";
    let sev = |src: &str| {
        let (_, d) = lower(src);
        d.iter()
            .map(|d| (d.code.clone(), d.severity))
            .collect::<Vec<_>>()
    };
    use yan_diag::Severity::{Error, Warning};
    assert_eq!(sev(body), [("W820".to_owned(), Warning)]);
    assert_eq!(
        sev(&format!("@deny(W820)\n{body}")),
        [("W820".to_owned(), Error)]
    );
    let c = |src: &str| {
        sev(src)
            .into_iter()
            .map(|(c, _)| c)
            .collect::<std::collections::BTreeSet<_>>()
    };
    assert!(c(&format!("@deny(W820)\n@expect(W820, reason=\"x\")\n{body}")).contains("E277"));
    assert!(c(&format!("@deny(E501)\n{body}")).contains("E278"));
}

#[test]
fn wire_names_rename_json_keys_csv_columns_and_tags() {
    let src = "@derive(Wire, Show, Eq)\n\
               type R = { @wire(name: \"user-id\") id: int, name: str }\n\n\
               @derive(Wire, Show, Eq)\n\
               type S = @wire(name: \"circle\") Circle(@wire(name: \"radius\") r: float) | Unit()\n\n\
               main() uses io =\n\
               \x20 io.print(json.dump[R](R(id: 1, name: \"a\")))\n\
               \x20 io.print(json.dump[S](Circle(r: 1.5)))\n\
               \x20 io.print(csv.dump[R]([R(id: 1, name: \"a\")]))\n\
               \x20 s = json.parse[S](\"{\\\"tag\\\":\\\"circle\\\",\\\"radius\\\":2}\") else e -> Unit()\n\
               \x20 io.print(json.dump[S](s))\n\
               \x20 old = json.parse[R](\"{\\\"id\\\":1,\\\"name\\\":\\\"a\\\"}\") else e -> R(id: 0, name: \"\")\n\
               \x20 io.print(\"\\(old.id)\")\n";
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let (m, d) = elaborate("t.yn", src, &h, Options::default()).expect("supported");
    assert!(d.is_empty(), "{d:?}");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "{\"user-id\":1,\"name\":\"a\"}\n{\"tag\":\"circle\",\"radius\":1.5}\n\
         user-id,name\n1,a\n\n{\"tag\":\"circle\",\"radius\":2.0}\n0\n"
    );
}

#[test]
fn item_level_wire_names_tag_and_unknown() {
    let src = r#"@derive(Wire, Show, Eq)
@wire(names={"id": "user-id"}, unknown="ignore")
class R:
    id: int
    name: str

@derive(Wire, Show, Eq)
@wire(names={"Circle": "circle", "r": "radius"}, tag="kind")
type S = Circle(r: float) | Unit()

@derive(Wire, Show, Eq)
@wire(names={"Red": "r", "Green": "g"})
type C = Red() | Green()

@derive(Wire, Show, Eq)
class P:
    c: C

pub def main() uses io:
    io.print(json.dump[R](R(id=1, name="a")))
    io.print(json.dump[S](Circle(r=1.5)))
    io.print(csv.dump[R]([R(id=1, name="a")]))
    io.print(csv.dump[P]([P(c=Green())]))
    s = json.parse[S]("{\"kind\":\"circle\",\"radius\":2}") else e -> Unit()
    io.print(json.dump[S](s))
    r = json.parse[R]("{\"user-id\":3,\"name\":\"b\",\"x\":0}") else e -> R(id=0, name="")
    io.print(f"{r.id}")
    rs = csv.parse[R]("user-id,name,extra\n4,c,z\n") else e -> []
    for x in rs:
        io.print(f"{x.id}")
    ps = csv.parse[P]("c\nr\n") else e -> []
    for x in ps:
        io.print(f"{x.c}")
"#;
    assert_eq!(
        run(src),
        "{\"user-id\":1,\"name\":\"a\"}\n{\"kind\":\"circle\",\"radius\":1.5}\n\
         user-id,name\n1,a\n\nc\ng\n\n{\"kind\":\"circle\",\"radius\":2.0}\n3\n4\nRed()\n"
    );
}

/// #1382: two sums that share a variant name and write it differently keep their own wire names
/// in json and csv; neither rename overwrites the other or reads as a second rename.
#[test]
fn shared_variant_keeps_each_sums_wire_name() {
    let src = r#"@derive(Wire, Show, Eq)
@wire(names={"Red": "r"})
type C = Red() | Green()

@derive(Wire, Show, Eq)
@wire(names={"Red": "rouge"})
type D = Red() | Blue()

@derive(Wire, Show, Eq)
class P:
    c: C
    d: D

pub def main() uses io:
    ps = [P(c=C.Red(), d=D.Red()), P(c=C.Green(), d=D.Blue())]
    out = csv.dump[P](ps)
    io.print(out)
    back = csv.parse[P](out) else err -> []
    io.print(back == ps)
    j = json.dump[P](P(c=C.Red(), d=D.Red()))
    io.print(j)
    io.print(json.parse[P](j) else err -> P(c=C.Green(), d=D.Blue()))
"#;
    assert_eq!(
        run(src),
        "c,d\nr,rouge\nGreen,Blue\n\nTrue\n{\"c\":{\"tag\":\"r\"},\"d\":{\"tag\":\"rouge\"}}\n\
         P(c=Red(), d=Red())\n"
    );
}

#[test]
fn item_level_wire_errors() {
    let diags = |src: &str| {
        let (_, d) = lower(src);
        d.iter().map(|d| d.code.clone()).collect::<Vec<_>>()
    };
    let rec = |w: &str| format!("@derive(Wire)\n@wire({w})\nclass R:\n    a: int\n    b: int\n");
    assert_eq!(diags(&rec("names={\"c\": \"x\"}")), ["E331"]);
    assert_eq!(diags(&rec("names={\"a\": \"x\", \"b\": \"x\"}")), ["E331"]);
    assert_eq!(diags(&rec("tag=\"k\"")), ["E331"]);
    assert_eq!(diags(&rec("unknown=\"maybe\"")), ["E331"]);
    let sum = "@derive(Wire)\n@wire(tag=\"k\")\ntype S = A(k: int) | B()\n";
    assert_eq!(diags(sum), ["E330"]);
    assert!(diags(&rec("names={\"a\": \"x\"}")).is_empty());
}

#[test]
fn sibling_channel_waits_are_e713_only_in_plain_par() {
    let codes = |kw: &str| {
        let src = format!(
            "pub def main() uses io:\n    with sched = sequential():\n        \
             tx, rx = Channel[int](0)\n        {kw}:\n            \
             tx.send(1) else e -> io.print(\"x\")\n            \
             v = rx.recv() else e -> -1\n            io.print(f\"{{v}}\")\n"
        );
        let (_, d) = lower(&src);
        d.iter().map(|d| d.code.clone()).collect::<Vec<_>>()
    };
    assert_eq!(codes("par"), ["E713"]);
    assert!(codes("par concurrent").is_empty());
}

#[test]
fn par_concurrent_under_bound_pool_is_e708() {
    let codes = |h: &str| {
        let src = format!(
            "pub def main() uses io:\n    with sched = {h}:\n        par concurrent:\n            \
             io.print(\"a\")\n            io.print(\"b\")\n"
        );
        let (_, d) = lower(&src);
        d.iter().map(|d| d.code.clone()).collect::<Vec<_>>()
    };
    assert_eq!(codes("pool()"), ["E708"]);
    assert!(codes("pct()").is_empty());
    assert_eq!(codes("sched.pool()"), ["E708"]);
    assert!(codes("sched.sequential()").is_empty());
    // A preview, which the module has not asked for.
    assert_eq!(codes("evented.sched()"), ["E001"]);
}

#[test]
fn par_concurrent_in_main_without_a_bound_sched_is_e708() {
    let body = "par concurrent:\n        io.print(\"a\")\n        io.print(\"b\")\n";
    let codes = |name: &str| {
        let (_, d) = lower(&format!("def {name}() uses io:\n    {body}"));
        d.iter().map(|d| d.code.clone()).collect::<Vec<_>>()
    };
    assert_eq!(codes("main"), ["E708"]);
    // Any other function takes the handler from its caller.
    assert!(codes("f").is_empty());
}

#[test]
fn par_concurrent_under_handler_without_concurrent_is_e708() {
    let src = "class H:\n    n: int\n\nimpl Sched for H:\n    def width(self: Self) -> int:\n        \
               return 1\n\npub def main() uses io:\n    with sched = H(n=1):\n        \
               par concurrent:\n            io.print(\"a\")\n            io.print(\"b\")\n";
    let (_, d) = lower(src);
    assert_eq!(
        d.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        ["E708"]
    );
}

#[test]
fn par_concurrent_under_handler_with_concurrent_is_clean() {
    let src = "class H:\n    n: int\n\nimpl Sched for H:\n    def width(self: Self) -> int:\n        \
               return 1\n\nimpl Concurrent for H: ...\n\npub def main() uses io:\n    \
               with sched = H(n=1):\n        par concurrent:\n            io.print(\"a\")\n            \
               io.print(\"b\")\n";
    let (_, d) = lower(src);
    assert!(d.is_empty(), "{d:?}");
}

fn edition_codes(value: &str) -> Vec<String> {
    let src = format!(
        "package: Package = Package(name=\"@a/b\", version=\"1.0.0\", yan=\">=1\", edition=\"{value}\")\n"
    );
    let (m, _) = yan_yag::parse("package.yag", &src, false);
    let (_, d) =
        elaborate("package.yag", &src, &m.expect("parses"), Options::default()).expect("supported");
    d.into_iter().map(|d| d.code).collect()
}

#[test]
fn named_editions_are_accepted() {
    for ok in ["next", "2026", "2027", "2031"] {
        assert!(edition_codes(ok).is_empty(), "{ok}");
    }
}

#[test]
fn malformed_editions_are_e332() {
    for bad in ["", "27", "2025", "20270", "v2027", "Next", "2027a"] {
        assert_eq!(edition_codes(bad), ["E332"], "{bad:?}");
    }
}

#[test]
fn unknown_manifest_fields_are_e018() {
    let codes = |field: &str| {
        let src = format!(
            "package: Package = Package(name=\"@a/b\", version=\"1.0.0\", edition=\"2026\", yan=\">=1\", {field}=1)\n"
        );
        let (m, _) = yan_yag::parse("package.yag", &src, false);
        let (_, d) = elaborate("package.yag", &src, &m.expect("parses"), Options::default())
            .expect("supported");
        d.into_iter().map(|d| d.code).collect::<Vec<_>>()
    };
    assert_eq!(codes("colour"), ["E018"]);
    assert!(codes("members").is_empty());
}

#[test]
fn missing_manifest_fields_are_e018() {
    let codes = |args: &str, file: &str| {
        let src = format!("package: Package = Package({args})\n");
        let (m, _) = yan_yag::parse(file, &src, false);
        let (_, d) =
            elaborate(file, &src, &m.expect("parses"), Options::default()).expect("supported");
        d.into_iter().map(|d| d.code).collect::<Vec<_>>()
    };
    assert_eq!(codes("name=\"@a/b\"", "package.yag"), ["E018"; 3]);
    assert!(codes("name=\"@a/b\"", "script.yag").is_empty());
    assert!(codes("name=\"@a/b\", members=[]", "package.yag").is_empty());
}

// Fail-transparent closures (spec 4.6): a failure inside a non-escaping closure argument is the caller's.
const FAILING_CALLBACK: &str = "class Bad:\n    code: int\n\nclass Other:\n    n: int\n\n\
    def check(x: int) -> int fail Bad:\n    if x < 0:\n        fail Bad(code=x)\n    return x\n\n\
    def apply(f: Callable[[int], int], x: int) -> int:\n    return f(x)\n\n";

#[test]
fn failing_closure_is_accepted_by_a_failing_caller() {
    let src = format!(
        "{FAILING_CALLBACK}def go(x: int) -> int fail Bad:\n    return apply(lambda v: check(v)?, x)\n\n\
         pub def main() uses io:\n    a = go(4) else err -> err.code\n    b = go(-2) else err -> err.code\n    io.print(f\"{{a}} {{b}}\")\n"
    );
    assert_eq!(run(&src), "4 -2\n");
}

#[test]
fn failing_closure_is_rejected_by_a_non_failing_caller() {
    let src = format!(
        "{FAILING_CALLBACK}def go(x: int) -> int:\n    return apply(lambda v: check(v)?, x)\n\npub def main() uses io:\n    io.print(f\"{{go(1)}}\")\n"
    );
    let (_, d) = lower(&src);
    assert!(d.iter().any(|d| d.code == "E310"), "{d:?}");
}

#[test]
fn failing_closure_is_rejected_by_a_caller_with_another_failure_type() {
    let src = format!(
        "{FAILING_CALLBACK}def go(x: int) -> int fail Other:\n    return apply(lambda v: check(v)?, x)\n\npub def main() uses io:\n    io.print(\"x\")\n"
    );
    let (m, d) = lower(&src);
    assert!(d.is_empty(), "{d:?}");
    let checked = yan_check::check("t.yag", &src, &m);
    assert!(checked.iter().any(|d| d.code == "E310"), "{checked:?}");
}

#[test]
fn an_arm_after_a_catch_all_is_w853() {
    let src = "\
pub def f(n: int) -> int:
    match n:
        case _:
            return 0
        case 1:
            return 1
";
    assert!(codes(src).contains(&"W853".to_owned()), "{:?}", codes(src));
}

#[test]
fn guards_that_cover_int_make_a_catch_all_unnecessary_and_a_later_arm_dead() {
    let ok = "\
pub def f(n: int) -> int:
    \"doc\"
    match n:
        case x if x < 0:
            return 0
        case x if x >= 0:
            return 1
";
    assert_eq!(codes(ok), Vec::<String>::new());
    let dead = "\
pub def f(n: int) -> int:
    \"doc\"
    match n:
        case x if x < 0:
            return 0
        case x if x >= 0:
            return 1
        case 5:
            return 2
";
    assert_eq!(codes(dead), ["W853"]);
    let partial = "\
pub def f(n: int) -> int:
    \"doc\"
    match n:
        case x if x < 0:
            return 0
";
    assert_eq!(codes(partial), ["E503"]);
}

/// Error codes from elaboration and Yan Core, where match coverage is checked (R606).
fn covered(src: &str) -> Vec<String> {
    let (m, d) = lower(src);
    let checked = yan_check::check_after("t.yag", src, &m, false, &d);
    d.into_iter()
        .chain(checked)
        .filter(|d| d.severity == yan_diag::Severity::Error)
        .map(|d| d.code)
        .collect()
}

#[test]
fn a_guarded_case_on_a_sum_covers_nothing() {
    // R606: `case A if c` may not match, so `A` is still to be handled (#3413).
    let src = |last: &str| {
        format!(
            "type S = A() | B()\n\npub def f(s: S, c: bool) -> int:\n    \"doc\"\n    match s:\n        case A() if c:\n            return 0\n{last}"
        )
    };
    assert_eq!(
        covered(&src("        case B():\n            return 1\n")),
        ["E503"]
    );
    let ok = "        case A():\n            return 1\n        case B():\n            return 2\n";
    assert_eq!(covered(&src(ok)), Vec::<String>::new());
    let wild = "        case other:\n            return 1\n";
    assert_eq!(covered(&src(wild)), Vec::<String>::new());
    let aliased = "        case other as whole:\n            return 1\n";
    assert_eq!(covered(&src(aliased)), Vec::<String>::new());
    // A generic sum is checked as its instance.
    let generic = |last: &str| {
        format!(
            "type M[T] = J(value: T) | N()\n\npub def g(m: M[int], c: bool) -> int:\n    \"doc\"\n    match m:\n        case J(value=v) if c:\n            return v\n{last}"
        )
    };
    assert_eq!(
        covered(&generic("        case N():\n            return 1\n")),
        ["E503"]
    );
    let both =
        "        case J(value=v):\n            return 0\n        case N():\n            return 1\n";
    assert_eq!(covered(&generic(both)), Vec::<String>::new());
    // A payload pattern covers only its values (#3947).
    let one =
        "        case J(value=1):\n            return 0\n        case N():\n            return 1\n";
    assert_eq!(covered(&generic(one)), ["E503"]);
}

#[test]
fn constant_time_rejects_secret_dependent_control_flow() {
    let body = |stmt: &str| {
        format!(
            "@constant_time\npub def f(s: Secret[int], t: list[int]) -> int:\n    \"doc\"\n    let k = s.expose()\n{stmt}    return 0\n"
        )
    };
    for bad in [
        "    if k > 0:\n        return 1\n",
        "    return t[k]\n",
        "    return 10 % k\n",
        "    let m = k + 1\n    while m > 0:\n        m -= 1\n",
    ] {
        assert!(codes(&body(bad)).contains(&"E424".to_owned()), "{bad}");
    }
    let ok = body("    let m = k + 1\n    let n = m * 2\n");
    assert!(!codes(&ok).contains(&"E424".to_owned()), "{:?}", codes(&ok));
}

#[test]
fn w853_offers_to_remove_the_whole_arm() {
    let src = "\
pub def f(n: int) -> int:
    \"doc\"
    match n:
        case _:
            return 0
        case 1:
            let a = 1
            return a
    return 2
";
    let d = lower(src).1;
    let w = d.iter().find(|d| d.code == "W853").expect("W853");
    let edit = &w.fixes[0]["edits"][0];
    assert_eq!(
        edit["search"],
        "        case 1:\n            let a = 1\n            return a\n"
    );
    assert_eq!(edit["text"], "");
}

fn cost_diags(src: &str) -> Vec<Diagnostic> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (_, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
    d.into_iter()
        .filter(|d| d.code != "W813" && d.code != "N21")
        .collect()
}

#[test]
fn a_cost_bound_outside_the_proof_fragment_that_no_input_breaks_is_w851() {
    let src = "\
def countdown(n: int) -> int:
    pre n >= 0
    cost steps <= n
    t = n
    while t > 0:
        t -= 1
    return t
";
    let d = cost_diags(src);
    let codes: Vec<&str> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["W851"], "{d:?}");
    assert!(d[0].message.contains("counter"), "{}", d[0].message);
}

#[test]
fn linear_cost_bounds_are_proven_and_raise_nothing() {
    let src = "\
def total(xs: list[int]) -> int:
    cost steps <= len(xs), alloc <= 0
    t = 0
    for x in xs:
        t += x
    return t

def build(n: int) -> list[int]:
    pre n >= 0
    cost steps <= n, alloc <= n + 1
    ys: list[int] = []
    for i in range(n):
        ys.append(i)
    return ys

def twice(xs: list[int]) -> int:
    cost steps <= 2 * len(xs) + 2
    return total(xs) + total(xs)

def pick(a: int, b: int) -> int:
    cost steps <= 0, alloc <= 0
    return a * b + 1 if a > b else b
";
    assert!(cost_diags(src).is_empty(), "{:?}", cost_diags(src));
}

#[test]
fn a_negative_bound_is_refuted_at_a_negative_input() {
    let src = "\
def upto(n: int) -> int:
    cost steps <= n
    t = 0
    for i in range(n):
        t += i
    return t
";
    let d = cost_diags(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].code, "E618");
    assert!(d[0].message.contains("n = -1"), "{}", d[0].message);
}

#[test]
fn a_refuted_cost_bound_is_e618_with_the_smallest_witness() {
    let src = "\
def pairs(xs: list[int]) -> int:
    cost steps <= 2 * len(xs) + 1
    t = 0
    for x in xs:
        for y in xs:
            t += x * y
    return t
";
    let d = cost_diags(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].code, "E618");
    assert_eq!(d[0].quote, "2 * len(xs) + 1");
    assert!(d[0].message.contains("len(xs) = 2"), "{}", d[0].message);
    assert_eq!(d[0].counterexample, Some(serde_json::json!({"len(xs)": 2})));
}

#[test]
fn an_alloc_bound_counts_fresh_heap_values_and_growth_and_is_proven_or_refuted() {
    let src = "\
def build(n: int) -> list[int]:
    pre n >= 0
    cost alloc <= n + 1
    ys: list[int] = []
    for i in range(n):
        ys.append(i)
    return ys

def shown(n: int) -> int:
    cost alloc <= 1
    t = 0
    for i in range(n):
        t += len(str(i))
    return t
";
    let d = cost_diags(src);
    let codes: Vec<&str> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["E618"], "{d:?}");
    assert!(d[0].message.contains("n = 2"), "{}", d[0].message);
    assert!(d[0].message.contains("allocations"), "{}", d[0].message);
}

#[test]
fn a_cost_probe_skips_inputs_that_break_pre_and_sees_through_fail() {
    let src = "\
class Big:
    n: int

def count(n: int) -> int fail Big:
    pre n >= 2
    cost steps <= 4
    if n > 100:
        fail Big(n=n)
    t = 0
    for i in range(n):
        t += i
    return t
";
    let d = cost_diags(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].code, "E618");
    assert!(d[0].message.contains("n = 5"), "{}", d[0].message);
}

#[test]
fn a_cost_counter_panics_with_kind_contract_at_run_time() {
    let src = "\
def spin(n: int) -> int:
    cost steps <= 3
    t = 0
    for i in range(n):
        t += i
    return t

pub def main() uses io:
    io.print(f\"{spin(3)}\")
    io.print(f\"{spin(4)}\")
";
    let (m, _) = lower(src);
    let mut out = Vec::new();
    let Err(yan_interp::Stop::Panic(p)) = yan_interp::run(&m, &mut out) else {
        panic!("the counter does not stop `spin(4)`");
    };
    assert_eq!(String::from_utf8(out).expect("utf-8"), "3\n");
    assert_eq!(p.kind, "contract");
    assert!(p.fields.iter().any(|(n, _)| n == "steps"), "{:?}", p.fields);
}

const SHARED_TYPES: &str = "def vol(w: int, h: int, d: int) -> int:\n    return w * 100 + h * 10 + d\n\nclass Box:\n    w: int\n    h: int\n    d: int\n\npub def main() uses io:\n    a = 2\n    b = 3\n    c = 4\n    io.print(f\"{vol(a, b, c)} {vol(a, b, 5)} {Box(a, b, c).h}\")\n";

#[test]
fn str_slices_and_int_of_str_are_n50_n51() {
    let src = "pub def main() uses io:\n    s = \"hello world\"\n    io.print(s[0:5])\n    io.print(s[-5:])\n    io.print(s[::-1])\n    io.print(s[3:100])\n    n = int(\" 12 \")\n    io.print(f\"{n + 1}\")\n";
    let (m, d) = lower(src);
    let codes: Vec<_> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["N50", "N50", "N50", "N50", "N51"], "{d:?}");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "hello\nworld\ndlrow olleh\nlo world\n13\n"
    );
}

#[test]
fn str_format_percent_and_input_are_n55_n56() {
    let src = "pub def main() uses io:\n    n = 3\n    x = 1.5\n    io.print(\"{} and {:.2f}\".format(n, x))\n    io.print(\"%d items, %5.2f|\" % (n, x))\n    io.print(\"{0}-{k}\".format(7, k=\"x\"))\n    io.print(f\"[{input()}]\")\n";
    let (m, d) = lower(src);
    let codes: Vec<_> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["N55", "N55", "N55", "N56"], "{d:?}");
    // The run reads given input, not the test process's stdin, which may never end (#2915).
    let mut out = Vec::new();
    yan_interp::run_with_input(&m, &mut out, b"").expect("runs");
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "3 and 1.50\n3 items,  1.50|\n7-x\n[]\n"
    );
    let mut out = Vec::new();
    yan_interp::run_with_input(&m, &mut out, b"typed\r\nmore").expect("runs");
    assert!(String::from_utf8(out).unwrap().ends_with("[typed]\n"));
}

#[test]
fn python_names_without_an_expression_are_e200_with_the_replacement() {
    for (src, hint) in [
        ("type(x)", "match"),
        ("isinstance(x, int)", "case Variant()"),
        ("open(\"a\")", "fs.read"),
        ("sys.getsizeof(x)", "size_of"),
    ] {
        let src = format!("pub def f(x: int):\n    y = {src}\n");
        let (_, d) = lower(&src);
        assert!(
            d.iter()
                .any(|d| d.code == "E200" && d.message.contains(hint)),
            "{src}: {d:?}"
        );
    }
}

#[test]
fn itertools_enumerates_in_python_order() {
    let src = "pub def main() uses io:\n    xs = [1, 2, 3]\n    io.print(f\"{list(itertools.permutations(xs, 2))}\")\n    io.print(f\"{list(itertools.combinations(xs, 2))}\")\n    io.print(f\"{list(itertools.combinations_with_replacement([1, 2], 2))}\")\n    io.print(f\"{list(itertools.product([1, 2], [3, 4]))}\")\n    io.print(f\"{list(itertools.pairwise(xs))}\")\n    io.print(f\"{list(itertools.accumulate(xs))}\")\n    io.print(f\"{list(itertools.accumulate(xs, lambda a, b: a * b, initial=2))}\")\n";
    let (m, d) = lower(src);
    assert!(
        d.iter().all(|d| d.code != "E200" && d.code != "E201"),
        "{d:?}"
    );
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "[[1, 2], [1, 3], [2, 1], [2, 3], [3, 1], [3, 2]]\n\
         [[1, 2], [1, 3], [2, 3]]\n\
         [[1, 1], [1, 2], [2, 2]]\n\
         [(1, 3), (1, 4), (2, 3), (2, 4)]\n\
         [(1, 2), (2, 3)]\n\
         [1, 3, 6]\n\
         [2, 2, 4, 12]\n"
    );
}

#[test]
fn int_of_a_bad_str_panics_with_conversion() {
    let (m, _) = lower("pub def main() uses io:\n    n = int(\"zz\")\n    io.print(f\"{n}\")\n");
    let mut out = Vec::new();
    let Err(yan_interp::Stop::Panic(p)) = yan_interp::run(&m, &mut out) else {
        panic!("int of a bad str does not panic");
    };
    assert_eq!(p.kind, "conversion");
}

#[test]
fn positional_args_for_shared_types_are_n44() {
    let (m, d) = lower(SHARED_TYPES);
    let codes: Vec<_> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["N49", "N49", "N49"], "{d:?}");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(String::from_utf8(out).unwrap(), "234 235 3\n");
}

#[test]
fn strict_keeps_e210_for_shared_types() {
    let (m, _) = yan_yag::parse("t.yag", SHARED_TYPES, true);
    let opts = Options {
        strict: true,
        ..Options::default()
    };
    let (_, d) = elaborate("t.yag", SHARED_TYPES, &m.expect("parses"), opts).expect("supported");
    assert!(d.iter().any(|d| d.code == "E210"), "{d:?}");
}

#[test]
fn a_keyword_empty_literal_takes_its_type_from_a_later_argument() {
    let src = "def f[T](seed: T, xs: list[T]) -> int:\n    ex f(1, [2]) == 1\n    _ = seed\n    return len(xs)\n\n\
def g[T](seed: T | None, d: dict[str, T]) -> int:\n    ex g(1, {}) == 0\n    _ = seed\n    return len(d)\n\n\
def k() -> int:\n    return f(xs=[], seed=1) + g(d={}, seed=1)\n";
    let (_, d) = lower(src);
    assert!(d.iter().all(|d| d.code != "E241"), "{d:?}");
}

#[test]
fn empty_literal_argument_takes_the_optional_parameter_type() {
    let src = "def n(xs: list[int] | None) -> int:\n    ex n([]) == 0\n    if xs is None:\n        return -1\n    return len(xs)\n\n\
def m(d: dict[str, int] | None = None) -> int:\n    ex m({}) == 0\n    return 0\n\n\
def k() -> int:\n    return n([]) + m({})\n";
    let (_, d) = lower(src);
    assert!(d.iter().all(|d| d.code != "E241"), "{d:?}");
    let (_, d) = lower("def k() -> int:\n    ys = []\n    return 0\n");
    assert!(d.iter().any(|d| d.code == "E241"), "{d:?}");
}

fn accuracy_diags(src: &str) -> Vec<Diagnostic> {
    lower(src)
        .1
        .into_iter()
        .filter(|d| d.code == "W852")
        .collect()
}

#[test]
fn cancelling_square_roots_are_w852_with_the_conjugate_fix() {
    // An upper bound rules out x = inf, where the conjugate gives 0.0 and the original NaN.
    let src = "\
import math

def gap(x: float) -> float:
    pre x > 1.0 and x < 1.0e150
    return math.sqrt(x + 1.0) - math.sqrt(x)
";
    let d = accuracy_diags(src);
    assert_eq!(d.len(), 1, "{d:?}");
    let fix = d[0]
        .fixes
        .first()
        .map(|f| f.to_string())
        .unwrap_or_else(|| d[0].message.clone());
    assert!(
        fix.contains("1.0 / (math.sqrt(x + 1.0) + math.sqrt(x))"),
        "{fix}"
    );
}

/// #2892 item 13: a fix must give the same value as the original on signed zeros, infinities
/// and NaN. With only `x > 1.0`, `x` may be inf, where `sqrt(x + 1.0) - sqrt(x)` is NaN and
/// every cancelled form is finite, so W852 reports the loss and offers no fix.
#[test]
fn w852_offers_no_fix_that_changes_an_infinite_input() {
    let src = "\
import math

def gap(x: float) -> float:
    pre x > 1.0
    return math.sqrt(x + 1.0) - math.sqrt(x)

def d(x: float) -> float:
    pre x > 1.0
    return (x + 1.0) * (x + 1.0) - x * x
";
    let d = accuracy_diags(src);
    assert_eq!(d.len(), 2, "{d:?}");
    for d in &d {
        assert!(d.fixes.is_empty(), "{d:?}");
        assert!(!d.message.contains('`'), "{}", d.message);
    }
}

#[test]
fn a_difference_of_squares_is_w852() {
    let src = "\
def d(x: float) -> float:
    pre x > 1.0 and x < 1.0e150
    return (x + 1.0) * (x + 1.0) - x * x
";
    let d = accuracy_diags(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].quote, "(x + 1.0) * (x + 1.0) - x * x");
    assert!(d[0].message.contains("loses 0.0"), "{}", d[0].message);
}

#[test]
fn accurate_or_narrowed_or_effectful_float_code_is_not_w852() {
    let src = "\
import math

def poly(x: float) -> float:
    return x * x + 2.0 * x

def near(x: float) -> float:
    pre x >= 0.0 and x <= 1.0
    return math.sqrt(x + 1.0) - math.sqrt(x)

def show(x: float) -> float uses io:
    io.print(\"x\")
    return math.sqrt(x + 1.0) - math.sqrt(x)
";
    assert_eq!(accuracy_diags(src), Vec::<Diagnostic>::new());
}

#[test]
fn w852_sampling_is_deterministic() {
    let src = "\
def gap(x: float) -> float:
    pre x > 1.0
    return 1.0 / (x + 1.0) - 1.0 / x
";
    let d = accuracy_diags(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d, accuracy_diags(src));
}

#[test]
fn raise_restores_extern_blocks() {
    let src = "unsafe extern \"C\" lib sort link \"sort\"\n\
               \x20 safe qsort_view(n: int, cmp: scoped (int, int) -> int)\n\
               \x20 unsafe free_greeting(p: int)\n\n\
               main() = 0\n";
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    // E902 (outside an ffi module) does not stop the block being elaborated.
    let (m, _) = elaborate("t.yn", src, &h, Options::default()).expect("supported");
    let raised = yan_hir::raise::raise(&m, &yan_surface::TriviaTable::default(), &StdInfo)
        .expect("raises")
        .module;
    let x = raised
        .items
        .iter()
        .find_map(|i| match &i.kind {
            yan_hir::ItemKind::Extern(x) => Some(x),
            _ => None,
        })
        .expect("extern block");
    assert_eq!(
        (x.abi.as_str(), x.lib.as_str(), x.link.as_deref()),
        ("C", "sort", Some("sort"))
    );
    assert_eq!(x.items.len(), 2);
    let yan_hir::XItem::Fn { safe, params, .. } = &x.items[0] else {
        panic!("fn")
    };
    assert!(*safe);
    assert_eq!(params[1].callback, Some(yan_hir::Callback::Scoped));
}

#[test]
fn manifest_outside_the_data_profile_is_e144() {
    let codes = |src: &str, file: &str| {
        let (m, _) = yan_yag::parse(file, src, false);
        let (_, d) =
            elaborate(file, src, &m.expect("parses"), Options::default()).expect("supported");
        d.into_iter().map(|d| d.code).collect::<Vec<_>>()
    };
    let pkg = |v: &str| {
        format!(
            "package: Package = Package(name=\"@a/b\", version={v}, edition=\"2026\", yan=\">=1\")\n"
        )
    };
    assert!(codes(&pkg("\"1.0.0\""), "package.yag").is_empty());
    assert_eq!(codes(&pkg("\"1.\" + \"0\""), "package.yag"), ["E144"]);
    assert_eq!(codes(&pkg("str(1)"), "package.yag"), ["E144"]);
    assert!(codes(&pkg("\"1.\" + \"0\""), "script.yag").is_empty());
}

fn access_codes(claim: &str) -> Vec<String> {
    let src = format!(
        "unsafe extern \"C\" lib k link \"k\"\n\
         \x20 {claim}\n\
         \x20 safe scale(a: Array[8, f64], n: int) -> Array[8, f64]\n\n\
         main() = 0\n"
    );
    let (ast, d) = yan_yn::parse("t.yn", &src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", &src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let (_, d) = elaborate("t.yn", &src, &h, Options::default()).expect("supported");
    d.into_iter()
        .filter(|d| d.code == "E284")
        .map(|d| d.message)
        .collect()
}

#[test]
fn access_claim_binds_every_array_operand_once() {
    let d = access_codes("@access(a: rows(0), out: elementwise)");
    assert!(d.is_empty(), "{d:?}");
    assert!(access_codes("@access(out: tile(4, 8), a: whole)").is_empty());
    let one = |c: &str| {
        let d = access_codes(c);
        assert_eq!(d.len(), 1, "{c}: {d:?}");
    };
    one("@access(a: whole)");
    one("@access(a: whole, a: whole, out: whole)");
    one("@access(a: whole, out: whole, b: whole)");
    one("@access(a: whole, n: whole, out: whole)");
    one("@access(a: rows(1), out: whole)");
    one("@access(a: tile(0, 4), out: whole)");
    one("@access(a: stripes(1), out: whole)");
}

#[test]
fn access_claim_on_extern_takes_a_halo() {
    let d = access_codes("@access(a: rows(0, halo: 1), out: elementwise)");
    assert!(d.is_empty(), "{d:?}");
    assert!(access_codes("@access(a: tile(4, 4, halo: 2), out: whole)").is_empty());
    let one = |c: &str| {
        let d = access_codes(c);
        assert_eq!(d.len(), 1, "{c}: {d:?}");
    };
    one("@access(a: rows(0, halo: 1, halo: 1), out: whole)");
    one("@access(a: rows(0, halo: -1), out: whole)");
    one("@access(a: rows(0, size: 1), out: whole)");
    one("@access(a: elementwise(halo: 1), out: whole)");
    one("@access(a: whole, out: rows(0, halo: 1))");
}

#[test]
fn yn_use_alias_renames_the_std_module_root() {
    let lower_yn = |src: &str| {
        let (ast, d) = yan_yn::parse("t.yn", src);
        assert!(d.is_empty(), "{d:?}");
        let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
        let opts = Options {
            yn: true,
            ..Options::default()
        };
        let (_, ed) = elaborate("t.yn", src, &h, opts).expect("supported");
        d.into_iter().chain(ed).map(|d| d.code).collect::<Vec<_>>()
    };
    let body = "main() -> () uses io =\n  io.print(t.concat(\"a\", \"b\"))\n";
    assert!(lower_yn(&format!("use std.text as t\n\n{body}")).is_empty());
    let (ast, _) = yan_yn::parse("t.yn", "use foo.bar as t\n");
    let (_, d) = yan_yn::lower("t.yn", "use foo.bar as t\n", &ast).expect("lowers");
    assert_eq!(d[0].code, "E017");
}

#[test]
fn generic_sum_constructors_take_arguments_from_the_expected_type_or_fields() {
    let decl = "type Maybe[T] = Just(value: T) | Nothing()\n\n";
    let ok = format!(
        "{decl}def f(m: Maybe[int]) -> int:\n    match m:\n        case Just(value=v):\n            return v\n        case Nothing():\n            return 0\n\n\
def g() -> int:\n    a: Maybe[int] = Nothing()\n    return f(a) + f(Just(value=1))\n"
    );
    let (items, d) = lower(&ok);
    assert!(
        d.iter().all(|d| d.severity != yan_diag::Severity::Error),
        "{d:?}"
    );
    let text = format!("{items:?}");
    assert!(
        text.contains("targs: [Type(Named(Named { path: [\"i64\"]"),
        "{text}"
    );
    let (_, d) = lower(&format!("{decl}def g() -> None:\n    n = Nothing()\n"));
    assert!(d.iter().any(|d| d.code == "E241"), "{d:?}");
}

#[test]
fn derive_wire_on_a_generic_sum_checks_arguments_at_the_instance() {
    let ok = "\
@derive(Wire)
type Box[T] = Full(value: T) | Empty()

def f(_: Box[int]) -> int:
    return 1

pub def main() uses io:
    io.print(\"hi\")
";
    assert_eq!(codes(ok), Vec::<String>::new());
    let bad = ok.replace("Box[int]", "Box[Fs]");
    assert_eq!(codes(&bad), ["E282"]);
    let plain = bad.replace("@derive(Wire)\n", "");
    assert_eq!(codes(&plain), Vec::<String>::new());
}

#[test]
fn binding_a_list_element_view_to_another_name_is_e413() {
    let src = "def f(xs: list[str]) -> str:\n    t = xs[0]\n    u = t\n    return u\n";
    let (_, d) = lower(src);
    assert_eq!(d.iter().filter(|d| d.code == "E413").count(), 1, "{d:?}");
}

#[test]
fn for_over_bytes_lowers_without_diagnostics() {
    let src = "def f(bs: bytes) -> int:\n    n = 0\n    for b in bs:\n        if b == 98:\n            n += 1\n    return n\n";
    let (_, d) = lower(src);
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn virtual_time_under_pool_is_e710() {
    let src = |sched: &str| {
        format!(
            "pub def main() uses io, time:\n    with sched = {sched}:\n        \
             with time = virtual(time.now()):\n            io.print(\"a\")\n"
        )
    };
    let codes = |s: &str| {
        lower(&src(s))
            .1
            .iter()
            .map(|d| d.code.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(codes("pool()"), ["E710"]);
    assert!(codes("sequential()").is_empty());
}

fn run_yn(src: &str) -> String {
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let (m, d) = elaborate("t.yn", src, &h, Options::default()).expect("supported");
    assert!(d.is_empty(), "{d:?}");
    let checked = yan_check::check("t.yn", src, &m);
    assert!(checked.is_empty(), "{checked:?}");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    String::from_utf8(out).expect("utf-8")
}

#[test]
fn a_declared_ref_record_returned_through_a_local_holds_no_view() {
    // RFC 0173 D3: a module's own `Ref` hides the arena reference, so it is no view to escape.
    let src = "type Ref[T] = { value: T }\n\n\
               hold(x: str) -> Ref[str] =\n  b = Ref(value: x)\n  c = b\n  c\n\n\
               main() uses io =\n  io.print(hold(\"a\").value)\n";
    assert_eq!(run_yn(src), "a\n");
}

#[test]
fn a_let_in_a_sibling_branch_leaves_a_var_mutable() {
    // #1744: mutability is the declaration's, not the name's.
    let src = "f(n: int) -> str =\n  if n == 0\n    var s = \"\"\n    s = s + \"a\"\n    return s\n\
               \x20 else if n == 1\n    let s = n\n    return \"\\(s)\"\n  \"z\"\n\n\
               pub main() uses io =\n  io.print(f(0) + f(1))\n";
    assert_eq!(run_yn(src), "a1\n");
}

#[test]
fn std_classes_are_found_after_a_quote_in_a_literal() {
    // #1744: `fs` after a `"\""` literal still declares `FsError`, which native code lays out.
    let src = "q() -> str = \"\\\"\"\n\n\
               pub main() uses io, fs =\n  let s = fs.read(\"/nonexistent\") else \"none\"\n\
               \x20 io.print(s + q())\n";
    let (ast, _) = yan_yn::parse("t.yn", src);
    let (h, _) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    let (m, d) = elaborate("t.yn", src, &h, Options::default()).expect("supported");
    assert!(d.is_empty(), "{d:?}");
    assert!(yan_core::print(&m).contains("record FsError"));
    assert_eq!(run_yn(src), "none\"\n");
}

#[test]
fn trait_methods_on_sum_values_dispatch_by_the_sum() {
    // #2138: a sum value does not carry its type at run time, and two sums share `A`.
    let src = "trait Tag:\n    def tag(self: Self) -> int: ...\n\n\
               type S = A() | B(n: int)\n\ntype T = A() | C()\n\n\
               impl Tag for S:\n    def tag(self: S) -> int:\n        match self:\n\
               \x20           case A():\n                return 0\n\
               \x20           case B(n):\n                return n\n\n\
               impl Tag for T:\n    def tag(self: T) -> int:\n        return 9\n\n\
               pub def main() uses io:\n    s: S = B(n=7)\n    t: T = T.A()\n\
               \x20   io.print(f\"{S.A().tag()} {s.tag()} {t.tag()}\")\n";
    assert_eq!(run(src), "0 7 9\n");
}

#[test]
fn a_returned_value_holding_a_view_of_a_local_is_e414() {
    let tok = "class Tok:\n    text: View[int]\n\n";
    let head = "def head(xs: View[int]) -> View[int] from xs:\n    return xs\n\n";
    assert_eq!(
        codes("def f() -> View[int]:\n    xs = [1]\n    return xs\n"),
        ["E414"]
    );
    assert_eq!(
        codes(&format!(
            "{tok}def f() -> Tok:\n    xs = [1]\n    return Tok(text=xs)\n"
        )),
        ["E414"]
    );
    assert_eq!(
        codes(&format!(
            "{tok}def f() -> Tok:\n    xs = [1]\n    t = Tok(text=xs)\n    return t\n"
        )),
        ["E414"]
    );
    assert_eq!(
        codes(&format!(
            "{head}def f(xs: View[int]) -> int:\n    h = head(xs)\n    g = lambda: len(h)\n    return 0\n"
        )),
        Vec::<String>::new()
    );
    let ok = format!(
        "{tok}{head}def f(xs: View[int]) -> Tok from xs:\n    v = head(xs)\n    t = Tok(text=v)\n    return t\n\n\
         def g(xs: View[int]) -> View[int] from xs:\n    v = xs\n    return head(v)\n"
    );
    assert!(codes(&ok).is_empty(), "{:?}", codes(&ok));
}

#[test]
fn a_view_of_a_parameter_field_returned_through_a_local_is_not_e414() {
    // #2524: `v = w.xs[a:b]` borrows the parameter `w`, and so does a call `from` it given
    // `&r.inner`; returning either under `from` is legal (4.5). The same through a local record
    // still escapes.
    let types = "class Windows:\n    xs: View[int]\n    pos: int\n\n\
                 class Rising:\n    inner: Windows\n\n";
    let ok = format!(
        "{types}def window(var w: Windows) -> View[int] from w:\n    v = w.xs[w.pos:w.pos + 2]\n\
         \x20   w.pos += 1\n    return v\n\n\
         def rising(var r: Rising) -> View[int] from r:\n    w = window(&r.inner)\n    return w\n\n\
         def next(var w: Windows) -> View[int] | None from w:\n    if w.pos >= len(w.xs):\n\
         \x20       return None\n    v = w.xs[w.pos:w.pos + 1]\n    w.pos += 1\n    return v\n\n\
         def opt(var r: Rising) -> View[int] | None from r:\n    w = next(&r.inner) else return None\n\
         \x20   return w\n\n\
         def first(xs: List[int]) -> View[int] from xs:\n    v: View[int] = xs[0:1]\n    return v\n"
    );
    assert!(codes(&ok).is_empty(), "{:?}", codes(&ok));
    // Unannotated, `v` is an owned copy (R1410), and its view is of a local.
    assert_eq!(
        codes("def first(xs: List[int]) -> View[int] from xs:\n    v = xs[0:1]\n    return v\n"),
        ["E414"]
    );
    assert_eq!(
        codes(&format!(
            "{types}def f() -> View[int]:\n    xs = [1, 2]\n    w = Windows(xs=xs, pos=0)\n\
             \x20   v = w.xs[0:1]\n    return v\n"
        )),
        ["E414"]
    );
    assert_eq!(
        codes("def f() -> View[int]:\n    xs = [1, 2]\n    return xs[0:1]\n"),
        ["E414"]
    );
}

/// The E402 and E414 codes that elaborating `src` reports, in order.
/// The E402 and E414 of `src`, which the loan analysis reports (RFC 0191 D5.1).
fn view_codes(src: &str) -> Vec<String> {
    let (m, d) = lower(src);
    let checked = yan_check::check_after("t.yag", src, &m, false, &d);
    d.into_iter()
        .chain(checked)
        .map(|d| d.code)
        .filter(|c| c == "E402" || c == "E414")
        .collect()
}

#[test]
fn a_tuple_list_or_some_display_returned_with_a_view_of_a_local_is_e414() {
    // #2454 items 2 and 3: a display at a type that holds a view lends what each element lends
    // at its own type, so a local list in a view position escapes (4.5).
    let tail = "def leak(p: View[int]) -> ";
    let local = ":\n    xs = [1, 2, 3]\n    return ";
    for (ret, value) in [
        ("tuple[View[int], int] from p", "(xs, len(p))"),
        ("View[int] | None from p", "Some(xs)"),
        ("list[View[int]] from p", "[xs, p]"),
        ("set[View[int]] from p", "{xs}"),
        (
            "tuple[View[int], int] from p",
            "(xs, 1) if len(p) > 0 else (p, 0)",
        ),
    ] {
        let src = format!("{tail}{ret}{local}{value}\n");
        assert_eq!(view_codes(&src), ["E414"], "{src}");
    }
    // The same displays over parameters, and a local copied into an owned element, are legal.
    let ok = "def keep(m: MutView[int]) -> list[MutView[int]] from m:\n    return [m]\n\n\
              def pair(p: View[int]) -> tuple[View[int], int] from p:\n    xs = [1, 2]\n\
              \x20   return (p, len(xs))\n\n\
              def opt(p: View[int]) -> View[int] | None from p:\n    return Some(p[0:1])\n\n\
              def owned(p: View[int]) -> tuple[View[int], list[int]] from p:\n    xs = [1]\n\
              \x20   return (p, xs)\n";
    assert!(view_codes(ok).is_empty(), "{:?}", view_codes(ok));
}

#[test]
fn a_view_of_a_local_stored_through_an_inout_parameter_is_e414() {
    // #2454 item 1: what an `inout` or `MutView` parameter holds is read by the caller after
    // the function returns, so a view of a local stored there escapes (4.5).
    let tok = "class Tok:\n    text: View[int]\n    kind: int\n\n";
    for body in [
        "def fill(var out: list[Tok]) -> None:\n    xs = [1]\n    out.append(Tok(text=xs, kind=1))\n",
        "def fill(var out: list[Tok]) -> None:\n    xs = [1]\n    out[0] = Tok(text=xs, kind=1)\n",
        "def fill(var out: list[Tok]) -> None:\n    xs = [1]\n    out = [Tok(text=xs, kind=1)]\n",
        "def fill(var out: Tok) -> None:\n    xs = [1]\n    out.text = xs[0:1]\n",
        "def fill(var out: list[View[int]]) -> None:\n    xs = [1]\n    out.append(xs)\n",
        "def fill(out: MutView[Tok]) -> None:\n    xs = [1]\n    out[0] = Tok(text=xs, kind=1)\n",
        // A narrowed name is stored at its declared type.
        "def fill(var out: list[View[int]] | None) -> None:\n    if out is not None:\n        xs = [1]\n        out = Some([xs])\n",
    ] {
        let src = format!("{tok}{body}");
        assert_eq!(view_codes(&src), ["E414"], "{src}");
    }
    // A view of another parameter is the caller's, which cannot see that `out` keeps it
    // (#3163).
    let src = format!(
        "{tok}def fill(var out: list[Tok], w: Tok) -> None:\n    out.append(Tok(text=w.text, kind=2))\n"
    );
    assert_eq!(view_codes(&src), ["E414"], "{src}");
    // A view of the parameter itself, an owned value, and a local container are legal.
    let ok = format!(
        "{tok}def fill(var w: Tok) -> None:\n    w.text = w.text[0:1]\n\n\
         def local() -> int:\n    xs = [1]\n    toks: list[Tok] = []\n    toks.append(Tok(text=xs, kind=1))\n\
         \x20   return len(toks)\n\n\
         def keep(var out: list[int] | None) -> None:\n    if out is not None:\n        xs = [1]\n\
         \x20       out = Some(xs)\n"
    );
    assert!(view_codes(&ok).is_empty(), "{:?}", view_codes(&ok));
}

#[test]
fn a_holder_of_a_closure_from_a_view_borrows_its_sources() {
    // #3265: a list, tuple, optional or record that holds a closure returned `from` a view
    // carries the closure's sources (4.5, R1416), so changing the source while it is live is
    // E402, also through an alias of the closure type; one that holds a closure capturing
    // nothing borrowed is not, and keeps no temporary when the closure is a call's result. A
    // field lends at its own type: an empty list of views lends nothing (#3275).
    let fns = "type F = Callable[[int], int]\n\n\
               class Holder:\n    f: Callable[[int], int]\n\n\
               class Aliased:\n    f: F\n\n\
               type Vs = List[View[int]]\n\n\
               class Many:\n    vs: Vs\n\n\
               class Maybe:\n    vs: List[View[int]] | None\n\n\
               class One:\n    v: View[int]\n\n\
               def adder(s: View[int]) -> Callable[[int], int] from s:\n    return lambda i: s[i] + 1\n\n\
               def plain() -> Callable[[int], int]:\n    return lambda i: i + 1\n\n";
    let main = "pub def main() uses io:\n    xs = [1, 2, 3]\n";
    for body in [
        "    fs: list[Callable[[int], int]] = []\n    fs.append(adder(xs))\n    xs.clear()\n\
         \x20   print(f\"{fs[0](1)}\")\n",
        "    p = (adder(xs), 1)\n    xs.clear()\n    g = p[0]\n    print(f\"{g(1)}\")\n",
        "    o: Callable[[int], int] | None = adder(xs)\n    xs.clear()\n    if o is not None:\n\
         \x20       print(f\"{o(1)}\")\n",
        "    h = Holder(f=adder(xs))\n    xs.clear()\n    g = h.f\n    print(f\"{g(1)}\")\n",
        "    h = Aliased(f=adder(xs))\n    xs.clear()\n    g = h.f\n    print(f\"{g(1)}\")\n",
        "    m = Many(vs=[xs])\n    xs.clear()\n    print(f\"{len(m.vs)}\")\n",
        "    m = Maybe(vs=[xs])\n    xs.clear()\n    print(f\"{m.vs is None}\")\n",
    ] {
        assert_eq!(
            view_codes(&format!("{fns}{main}{body}")),
            ["E402"],
            "{body}"
        );
    }
    let ok = "    fs: list[Callable[[int], int]] = []\n    fs.append(lambda i: i + 1)\n\
              \x20   xs.clear()\n    h = Holder(f=adder(xs))\n    g = h.f\n    print(f\"{fs[0](1)} {g(0)}\")\n\
              \x20   p = Holder(f=plain())\n    q = p.f\n    print(f\"{q(1)}\")\n\
              \x20   m = Many(vs=[])\n    print(f\"{len(m.vs)}\")\n\
              \x20   n = Maybe(vs=[])\n    o = Maybe(vs=None)\n    print(f\"{n.vs is None} {o.vs is None}\")\n";
    let src = format!("{fns}{main}{ok}");
    assert!(view_codes(&src).is_empty(), "{:?}", view_codes(&src));
    // A view field views an owned call result, a temporary.
    let tmp = "    o = One(v=xs.concat(xs))\n    print(f\"{len(o.v)}\")\n";
    assert_eq!(view_codes(&format!("{fns}{main}{tmp}")), ["E414"]);
}

#[test]
fn overlapping_views_in_one_statement_are_e402() {
    // #3079: two views of one statement over one source, one lent for writing, whatever form
    // holds them: a tuple, a call's result and its source, a constructor (4.3, 4.5).
    let fns = "def tail(m: MutView[int]) -> MutView[int] from m:\n    return m[1:]\n\n\
               def look(v: View[int]) -> View[int] from v:\n    return v\n\n\
               def both(a: MutView[int], b: MutView[int]) -> int:\n    return len(a) + len(b)\n\n\
               def put(m: MutView[int], v: View[int]) -> None:\n    m[0] = v[1]\n\n\
               def halves(m: MutView[int], k: int) -> tuple[MutView[int], MutView[int]] from m:\n\
               \x20   return (m[:k], m[k:])\n\n";
    let main = "pub def main() uses io:\n    xs = [1, 2, 3, 4]\n";
    for body in [
        "    a, b = (tail(&xs), look(xs))\n    print(f\"{a} {b}\")\n",
        "    t = (tail(&xs), tail(&xs))\n    print(f\"{t}\")\n",
        "    n = both(tail(&xs), &xs)\n    print(f\"{n}\")\n",
        "    m = tail(&xs)\n    n = both(m, &xs)\n    print(f\"{n}\")\n",
        "    put(&xs, xs)\n    print(f\"{xs}\")\n",
        "    a = [tail(&xs), look(xs)]\n    print(f\"{a}\")\n",
        "    a, b = halves(&xs, 2)\n    n = both(&a, &xs[0:1])\n    print(f\"{n}\")\n",
        "    a, b = halves(&xs, 2)\n    xs = [9]\n    print(f\"{a}\")\n",
    ] {
        let src = format!("{fns}{main}{body}");
        assert_eq!(view_codes(&src), ["E402"], "{body}");
    }
    // A conditional's arms, two read-only views, slices that split at one position, the
    // parts of one unpacked tuple and views of two lists are legal.
    let ok = format!(
        "{fns}{main}    ys = [5, 6]\n\
         \x20   k = len(tail(&xs)) if len(ys) > 1 else len(look(xs))\n\
         \x20   b = (look(xs), look(xs))\n\
         \x20   c, d = halves(&ys, 1)\n\
         \x20   n = both(&c, &d)\n\
         \x20   print(f\"{{k}} {{b}} {{n}}\")\n\
         \x20   p = halves(&xs, 2)\n\
         \x20   print(f\"{{p}}\")\n\n\
         def split(m: MutView[int], k: int) -> int:\n    n = both(&m[:k], &m[k:])\n\
         \x20   return n + both(&m[0:1], &m[1:2])\n"
    );
    assert!(view_codes(&ok).is_empty(), "{:?}", view_codes(&ok));
}

#[test]
fn a_part_captured_by_a_returned_closure_is_lent_from_its_source() {
    // #3408 item 1: a closure that captures one part of a `from m` parameter returns a view
    // lent from `m`, so no E406 (4.5, R1404).
    let src = "def make(m: View[int], k: int) -> Callable[[], int] from m:\n\
               \x20   a, b = (m[:k], m[k:])\n    return lambda: len(a)\n";
    let codes: Vec<String> = lower(src).1.into_iter().map(|d| d.code).collect();
    assert!(!codes.iter().any(|c| c == "E406"), "{codes:?}");
}

#[test]
fn a_union_of_a_part_and_its_whole_source_proves_no_part() {
    // #3408 item 2: `a if flag else m` may be all of `m`, so it overlaps the other half,
    // directly or through a second split (4.3, 4.5).
    let fns = "def halves(m: MutView[int], k: int) -> tuple[MutView[int], MutView[int]] from m:\n\
               \x20   return (m[:k], m[k:])\n\n\
               def both(a: MutView[int], b: MutView[int]) -> int:\n    return len(a) + len(b)\n\n\
               def f(m: MutView[int], flag: bool) -> int:\n    a, b = halves(&m, 2)\n";
    for body in [
        "    c = a if flag else m\n    d, e = halves(&c, 1)\n    return both(&e, &b)\n",
        "    c = a if flag else m\n    return both(&c, &b)\n",
    ] {
        let src = format!("{fns}{body}");
        assert_eq!(view_codes(&src), ["E402"], "{body}");
    }
    // Both arms the same part still proves it.
    let ok = format!("{fns}    c = a if flag else a\n    return both(&c, &b)\n");
    assert!(view_codes(&ok).is_empty(), "{:?}", view_codes(&ok));
}

/// The view-check codes of a Yan module.
fn yn_view_codes(src: &str) -> Vec<String> {
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let (m, d) = elaborate("t.yn", src, &h, Options::default()).expect("supported");
    let checked = yan_check::check_after("t.yn", src, &m, false, &d);
    let codes = d.into_iter().chain(checked).map(|d| d.code);
    codes.filter(|c| c == "E402" || c == "E414").collect()
}

#[test]
fn a_generic_wrapper_of_the_arena_ref_lends_the_arena() {
    // RFC 0173 D3 review: only a module's own `Ref` hides the arena reference. Without one, a
    // generic record with a `Ref[T]` field holds a view at every argument and its value lends
    // the arena, so assigning the arena while it is live is E402 and returning it is E414
    // (4.5, 4.7, R1415).
    let wrap = "type Wrap[T] = { r: Ref[T] }\n\n";
    let assign = format!(
        "{wrap}main() uses io =\n  var arena = Arena()\n  let r = arena.alloc(1)\n  \
         let w = Wrap(r: r)\n  arena = Arena()\n  io.print(\"\\(w.r.get())\")\n"
    );
    assert_eq!(yn_view_codes(&assign), ["E402"], "{assign}");
    let escape = format!(
        "{wrap}f() -> Wrap[int] =\n  let arena = Arena()\n  let r = arena.alloc(1)\n  Wrap(r: r)\n"
    );
    assert_eq!(yn_view_codes(&escape), ["E414"], "{escape}");
}

#[test]
fn a_closure_made_in_a_fallback_block_may_write_its_captured_var_parameter() {
    // `change` is made in the fallback block, and its call may reset `k` between the two
    // slices (4.3, 4.6).
    let src = |make: &str| {
        format!(
            "reset(var k: int) -> int =\n  k = 0\n  0\n\n\
             use_views(a: MutView[int], n: int, b: MutView[int]) -> int = len(a) + n + len(b)\n\n\
             g() -> int? = None\n\n\
             f(m: MutView[int], var k: int) -> int =\n  let x = g() else\n{make}\
             \x20   return use_views(a: &m[..k], n: 0, b: &m[k..])\n  x\n"
        )
    };
    let made = src("    let change: () -> int = () -> reset(&k)\n");
    assert_eq!(yn_view_codes(&made), ["E402"], "{made}");
    let plain = src("");
    assert!(
        yn_view_codes(&plain).is_empty(),
        "{:?}",
        yn_view_codes(&plain)
    );
}

#[test]
fn a_slice_bound_changed_between_two_slices_of_one_statement_proves_no_split() {
    // `m[:k]` and `m[k:]` split at one position only while `k` holds one value: here the first
    // slice is taken before `reset(&k)` changes `k` and the second after, so the two
    // `MutView`s may overlap (4.3, 4.5, #3079).
    let fns = "def reset(var k: int) -> int:\n    k = 0\n    return 0\n\n\
               def use_views(a: MutView[int], z: int, b: MutView[int]) -> int:\n\
               \x20   a[0] = 7\n    return len(a) + len(b) + z\n\n\
               def keep(m: MutView[int]) -> MutView[int] from m:\n    return m\n\n";
    for body in [
        "    var j = k\n    return use_views(&m[:j], reset(&j), &m[j:])\n",
        "    var j = k\n    t = (keep(&m[:j]), reset(&j), keep(&m[j:]))\n    return len(t[0])\n",
    ] {
        let src = format!("{fns}def f(m: MutView[int], k: int) -> int:\n{body}");
        assert!(view_codes(&src).contains(&"E402".to_owned()), "{src}");
    }
    // A closure that captures a `var` parameter by reference can change it when called.
    let src = format!(
        "{fns}def f(m: MutView[int], var k: int) -> int:\n\
         \x20   change: Callable[[], int] = lambda: reset(&k)\n\
         \x20   return use_views(&m[:k], change(), &m[k:])\n"
    );
    assert!(view_codes(&src).contains(&"E402".to_owned()), "{src}");
    // The bound fixed over the statement still proves the split, and so does a literal one
    // beside a changed bound.
    let ok = format!(
        "{fns}def f(m: MutView[int], k: int) -> int:\n    var j = k\n\
         \x20   n = use_views(&m[:j], 0, &m[j:])\n    n = n + reset(&j)\n\
         \x20   n = n + use_views(&m[:2], reset(&j), &m[2:])\n\
         \x20   t = (keep(&m[:j]), keep(&m[j:]))\n    return n + len(t[0])\n"
    );
    assert!(view_codes(&ok).is_empty(), "{:?}", view_codes(&ok));
}

#[test]
fn an_annotated_assignment_to_a_var_parameter_stores_into_it() {
    // `out` is the parameter, so it would keep a view of the local `xs` past the call (4.5,
    // R214, #3437).
    let src = "def f(var out: list[View[int]]) -> None:\n    xs = [1]\n\
               \x20   out: list[View[int]] = [xs]\n";
    assert_eq!(view_codes(src), ["E414"]);
}

#[test]
fn a_lambda_parameter_is_not_the_outer_binding_it_hides() {
    // Nor is a parameter the captured `var` parameter of the same name a call may write.
    let src = "def reset(var k: int) -> int:\n    k = 0\n    return 0\n\n\
               def both(a: MutView[int], b: MutView[int]) -> int:\n    return len(a) + len(b)\n\n\
               def f(m: MutView[int], var k: int) -> int:\n\
               \x20   change: Callable[[], int] = lambda: reset(&k)\n\
               \x20   split: Callable[[MutView[int], int], int] = lambda p, k: both(&p[:k], &p[k:])\n\
               \x20   return split(m, k) + change()\n";
    assert!(view_codes(src).is_empty(), "{:?}", view_codes(src));
    // `a` views the outer list `xs`; the parameter `xs` is another value, so passing both
    // writes nothing `a` reads (4.5, 4.6).
    let src = |p: &str| {
        format!(
            "def tail(m: MutView[int]) -> MutView[int] from m:\n    return m[1:]\n\n\
             def both(a: MutView[int], b: MutView[int]) -> int:\n    return len(a) + len(b)\n\n\
             def f(ys: MutView[int]) -> int:\n    xs = [1, 2, 3]\n    a = tail(&xs)\n\
             \x20   cb: Callable[[MutView[int]], int] = lambda {p}: both(a, {p})\n\
             \x20   return cb(ys)\n"
        )
    };
    for p in ["xs", "q"] {
        assert!(view_codes(&src(p)).is_empty(), "{:?}", view_codes(&src(p)));
    }
    // So in a lambda nested in its body, and the outer loan holds again after it (#3171 item 6).
    let src = |after: &str| {
        format!(
            "def tail(m: MutView[int]) -> MutView[int] from m:\n    return m[1:]\n\n\
             def both(a: MutView[int], b: MutView[int]) -> int:\n    return len(a) + len(b)\n\n\
             def invoke(f: Callable[[], int]) -> int:\n    return f()\n\n\
             def f(ys: MutView[int]) -> int:\n    xs = [1, 2, 3]\n    a = tail(&xs)\n\
             \x20   cb: Callable[[MutView[int]], int] = lambda xs: invoke(lambda: both(a, xs))\n\
             \x20   return cb(ys){after}\n"
        )
    };
    assert!(
        view_codes(&src("")).is_empty(),
        "{:?}",
        view_codes(&src(""))
    );
    assert_eq!(view_codes(&src(" + both(a, &xs)")), ["E402"]);
}

#[test]
fn a_block_binding_keeps_the_loans_of_the_one_it_hides_apart() {
    // The annotated `out` in the block assigns the outer one (R214, #3437), so after the block
    // `out` may view `xs` or `ys` and a write to either is E402, while a write to the loop's own
    // `zs` leaves the outer view `a` alone (#3171 item 8). `a` views its own list: a view of
    // `ys` beside the unique `a` would be E402 itself.
    let src = |write: &str| {
        format!(
            "def tail(m: MutView[int]) -> MutView[int] from m:\n    return m[1:]\n\n\
             def f(c: bool) -> int:\n    xs = [1, 2]\n    ys = [3]\n    zs = [6]\n\
             \x20   a = tail(&zs)\n    out: list[View[int]] = [ys]\n    n = 0\n    if c:\n\
             \x20       out: list[View[int]] = [xs]\n        for zs in [[4]]:\n\
             \x20           zs.append(5)\n        n = len(out)\n\
             \x20   {write}.append(4)\n    return len(out) + len(a) + n\n"
        )
    };
    assert_eq!(view_codes(&src("xs")), ["E402"]);
    assert_eq!(view_codes(&src("ys")), ["E402"]);
    // So past a `break` out of the block, and a guarded case's body (#3361).
    let rebind = "out: list[View[int]] = [xs]";
    for block in [
        format!("    while c:\n        {rebind}\n        if len(out) > 0:\n            break\n"),
        format!(
            "    match c:\n        case True if c:\n            {rebind}\n\
             \x20       case _:\n            pass\n"
        ),
    ] {
        let src = |write: &str| {
            format!(
                "def f(c: bool) -> int:\n    xs = [1, 2]\n    ys = [3]\n\
                 \x20   out: list[View[int]] = [ys]\n{block}\
                 \x20   {write}.append(4)\n    return len(out)\n"
            )
        };
        assert_eq!(view_codes(&src("xs")), ["E402"], "{}", src("xs"));
        assert_eq!(view_codes(&src("ys")), ["E402"], "{}", src("ys"));
    }
}

#[test]
fn a_hidden_binding_still_lends_while_its_block_runs() {
    // A write to what the hidden `out` borrows is E402 while `out` is read after the loop.
    let src = "def f() -> int:\n    ys = [1, 2]\n    out: list[View[int]] = [ys]\n\
               \x20   items: list[list[View[int]]] = [[]]\n    for out in items:\n\
               \x20       ys.append(3)\n    return len(out[0])\n";
    assert_eq!(view_codes(src), ["E402"]);
    // A view of a hidden parameter still lends from the parameter, not a local (4.6).
    let src = "def f(xs: View[int]) -> View[int] from xs:\n    a = xs\n\
               \x20   for xs in [[3]]:\n        return a\n    return a\n";
    assert!(view_codes(src).is_empty(), "{:?}", view_codes(src));
    // An annotation cannot hide the parameter: it assigns it, and another type is E201 (R214).
    for (head, ind) in [("", "    "), ("    if c:\n", "        ")] {
        let src = format!(
            "def f(xs: View[int], c: bool) -> View[int] from xs:\n{head}\
             {ind}xs: list[int] = [1, 2]\n{ind}a: View[int] = xs\n\
             {ind}for xs in [[3]]:\n{ind}    return a\n{ind}return a\n"
        );
        let lines: Vec<u32> = lower(&src)
            .1
            .into_iter()
            .filter(|d| d.code == "E201")
            .map(|d| d.span.line)
            .collect();
        // The branch's form also misses a final `return`, a second E201 on the `if`.
        let at = if head.is_empty() { 2 } else { 3 };
        assert!(lines.contains(&at), "{src}: {lines:?}");
    }
}

#[test]
fn an_annotated_assignment_to_a_bound_local_assigns_it() {
    // As in Python: the annotation names the binding's type, and the branch's assignment is
    // seen after it (14.1, R214, #3437).
    let src = "def best(xs: list[int]) -> int:\n    b = 0\n    for x in xs:\n\
               \x20       if x > b:\n            b: int = x\n    return b\n\n\
               pub def main() uses io:\n    y = 1\n    if True:\n        y: int = 7\n\
               \x20   io.print(f\"{best([3, 9, 4])} {y}\")\n";
    assert_eq!(run(src), "9 7\n");
    // Another type needs a new name.
    let src = "def f(p: int | None) -> int:\n    out = p\n    if out is not None:\n\
               \x20       out: int = 5\n        return out\n    return 0\n";
    let codes: Vec<String> = lower(src).1.into_iter().map(|d| d.code).collect();
    assert_eq!(codes, ["E201"]);
    // The annotation prints back, so the module round-trips (16.5 law 1).
    let src = "def f() -> int:\n    y = 1\n    y: int = 7\n    return y\n";
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
    // A store to a loop target that hides an `inout` parameter does not leave through it.
    let src = "def f(var out: list[View[int]]) -> int:\n    xs = [1]\n\
               \x20   items: list[list[View[int]]] = [[]]\n    for out in items:\n\
               \x20       out: list[View[int]] = [xs]\n        return len(out)\n    return 0\n";
    assert!(view_codes(src).is_empty(), "{:?}", view_codes(src));
    // A `for` target and a lambda parameter of the same name are new bindings, within their
    // scope (R962).
    for body in [
        "        for out in [5]:\n            return out\n        return 9\n",
        "        g = lambda out: out + 4\n        return g(1) + out\n",
    ] {
        let src = format!(
            "def f(p: int | None) -> int:\n    out = p\n    if out is not None:\n{body}\
             \x20   return 0\n\npub def main() uses io:\n    io.print(str(f(1)))\n"
        );
        assert_eq!(
            run(&src),
            if body.contains("for") { "5\n" } else { "6\n" },
            "{src}"
        );
    }
}

#[test]
fn disjoint_slices_of_one_owned_list_pass_together() {
    // Yan Core sees one loan of `xs` for the call, as for slices of a `MutView` parameter, so
    // the split the surface pass proves is accepted by both checkers (4.5, #3167, #3171 item 3).
    let fns = "def both(a: MutView[int], b: MutView[int]) -> int:\n\
               \x20   for j in range(len(a)):\n        a[j] = 9\n\
               \x20   for j in range(len(b)):\n        b[j] = 8\n    return len(a) * 10 + len(b)\n\n";
    let ok = format!(
        "{fns}pub def main() uses io:\n    xs = [1, 2, 3, 4, 5]\n    k = 2\n\
         \x20   n = both(a=&xs[0:1], b=&xs[1:2])\n    m = both(a=&xs[:k], b=&xs[k:])\n\
         \x20   io.print(f\"{{n}} {{m}} {{xs}}\")\n"
    );
    assert_eq!(run(&ok), "11 23 [9, 9, 8, 8, 8]\n");
    // Slices that may meet, or the whole list beside a slice, are still E402.
    for args in ["a=&xs[0:2], b=&xs[1:3]", "a=&xs, b=&xs[0:1]"] {
        let bad = format!("{fns}def f() -> int:\n    xs = [1, 2, 3]\n    return both({args})\n");
        assert_eq!(view_codes(&bad), ["E402"], "{bad}");
    }
}

#[test]
fn an_optional_slice_bound_proves_no_split() {
    // `m[:k]` and `m[k:]` with `k: int | None` both cover all of `m` when `k` is `None`, so
    // equal names prove a split only for a bound that is an integer (4.3, 4.5).
    let both =
        "def both(a: MutView[int], b: MutView[int]) -> int:\n    a[0] = 7\n    return b[0]\n\n";
    let bad = format!(
        "{both}def f(m: MutView[int], k: int | None) -> int:\n    return both(&m[:k], &m[k:])\n"
    );
    assert_eq!(view_codes(&bad), ["E402"], "{bad}");
    let ok =
        format!("{both}def f(m: MutView[int], k: int) -> int:\n    return both(&m[:k], &m[k:])\n");
    assert!(view_codes(&ok).is_empty(), "{:?}", view_codes(&ok));
    // An operand of `and` or `or` that proves the bound present guards the other (#3171 item
    // 5); the bound is still unproven where the guard does not hold, or when the statement
    // changes it.
    let guarded = |body: &str| {
        format!("{both}def f(m: MutView[int], k: int | None) -> bool:\n    return {body}\n")
    };
    for body in [
        "k is not None and both(&m[:k], &m[k:]) > 0",
        "k is None or both(&m[:k], &m[k:]) > 0",
    ] {
        assert!(
            view_codes(&guarded(body)).is_empty(),
            "{body}: {:?}",
            view_codes(&guarded(body))
        );
    }
    for body in [
        "k is None and both(&m[:k], &m[k:]) > 0",
        "k is not None or both(&m[:k], &m[k:]) > 0",
    ] {
        assert_eq!(view_codes(&guarded(body)), ["E402"], "{body}");
    }
    // A lambda's bound has its parameter's type, which only its own scope knows.
    let lam = |k: &str| {
        format!(
            "{both}def make() -> Callable[[MutView[int], {k}], int]:\n\
             \x20   f: Callable[[MutView[int], {k}], int] = lambda m, k: both(&m[:k], &m[k:])\n\
             \x20   return f\n"
        )
    };
    assert!(
        view_codes(&lam("int")).is_empty(),
        "{:?}",
        view_codes(&lam("int"))
    );
    assert_eq!(
        view_codes(&lam("int | None")),
        ["E402"],
        "{}",
        lam("int | None")
    );
    // A lambda left for its first call has the types of that call's arguments.
    let pending = |k: &str| {
        format!(
            "{both}def f(m: MutView[int], k: {k}) -> int:\n\
             \x20   split = lambda p, q: both(&p[:q], &p[q:])\n    return split(m, k)\n"
        )
    };
    assert!(
        view_codes(&pending("int")).is_empty(),
        "{:?}",
        view_codes(&pending("int"))
    );
    assert_eq!(
        view_codes(&pending("int | None")),
        ["E402"],
        "{}",
        pending("int | None")
    );
}

#[test]
fn a_view_of_a_local_assigned_to_an_inout_list_parameter_is_e414() {
    // #2454: `out = [xs]` builds the list at `out`'s own type, `list[View[int]]`, so `xs` is
    // viewed and the view outlives it through the caller's list (4.5). The same at an element
    // and through an unpacking.
    for body in [
        "def fill(var out: list[View[int]]) -> None:\n    xs = [1, 2, 3]\n    out = [xs]\n",
        "def fill(var out: list[View[int]]) -> None:\n    xs = [1, 2, 3]\n    out[0] = xs\n",
        "def fill(var out: View[int], var n: int) -> None:\n    xs = [1, 2, 3]\n    n, out = (1, xs)\n",
        "def fill(var out: dict[int, View[int]]) -> None:\n    xs = [1, 2, 3]\n    out = {0: xs}\n",
        "def leak(p: View[int]) -> tuple[dict[int, View[int]], int] from p:\n    xs = [1, 2, 3]\n    return ({0: xs}, len(p))\n",
        "def leak(p: View[int]) -> tuple[list[View[int]], View[int]] from p:\n    xs = [1]\n    out: list[View[int]] = [xs]\n    return (out, p)\n",
    ] {
        assert_eq!(view_codes(body), ["E414"], "{body}");
    }
    // A view of another parameter is the caller's, which cannot see that `out` keeps it
    // (#3163).
    for body in [
        "def keep(var out: list[View[int]], p: View[int]) -> None:\n    out = [p]\n",
        "def map(var out: dict[int, View[int]], p: View[int]) -> None:\n    out = {0: p}\n",
    ] {
        assert_eq!(view_codes(body), ["E414"], "{body}");
    }
    // An owned element stays owned.
    let ok = "def fill(var out: list[list[int]]) -> None:\n    xs = [1, 2, 3]\n    out = [xs]\n\n\
              def own(var out: dict[int, list[int]]) -> None:\n    xs = [1]\n    out = {0: xs}\n\n\
              def again(p: View[int]) -> tuple[list[list[int]], View[int]] from p:\n\
              \x20   xs = [1]\n    ps: list[View[int]] = [p]\n    out: list[list[int]] = [xs]\n\
              \x20   return (out, ps[0])\n";
    assert!(view_codes(ok).is_empty(), "{:?}", view_codes(ok));
}

#[test]
fn an_ok_or_err_holding_a_view_of_a_local_returned_is_e414() {
    // #2454: `Ok(v)` and `Err(v)` hold `v` at the `Result`'s own component type, so a local
    // list there is viewed and escapes (4.5).
    let head = "def leak(p: View[int]) -> ";
    let local = ":\n    xs = [1, 2, 3]\n    return ";
    for (ret, value) in [
        (
            "tuple[Result[View[int], int], int] from p",
            "(Ok(xs), len(p))",
        ),
        ("list[Result[View[int], int]] from p", "[Ok(xs), Ok(p)]"),
        ("list[Result[int, View[int]]] from p", "[Err(xs)]"),
    ] {
        let src = format!("{head}{ret}{local}{value}\n");
        assert_eq!(view_codes(&src), ["E414"], "{src}");
    }
    // A payload that borrows the parameter named in `from`, or an owned one, is legal.
    let ok = "def keep(p: View[int]) -> tuple[Result[View[int], int], int] from p:\n\
              \x20   return (Ok(p[0:1]), 1)\n\n\
              def own(p: View[int]) -> tuple[Result[list[int], int], View[int]] from p:\n\
              \x20   xs = [1]\n    return (Ok(xs), p)\n";
    assert!(view_codes(ok).is_empty(), "{:?}", view_codes(ok));
}

#[test]
fn a_local_that_may_be_either_part_of_a_tuple_overlaps_each() {
    // #3079: `c = a if flag else b` may be either part, so it overlaps `a`; two parts are
    // apart only when each loan can reach its one part and nothing else (4.3, 4.5).
    let fns = "def halves(m: MutView[int], k: int) -> tuple[MutView[int], MutView[int]] from m:\n\
               \x20   return (m[:k], m[k:])\n\n\
               def both(a: MutView[int], b: MutView[int]) -> int:\n    return len(a) + len(b)\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3, 4]\n    flag = len(xs) > 2\n\
               \x20   a, b = halves(&xs, 2)\n";
    for body in [
        "    c = a if flag else b\n    n = both(&c, &a)\n    print(f\"{n}\")\n",
        "    c = a if flag else b\n    n = both(&b, &c)\n    print(f\"{n}\")\n",
        "    c = a\n    n = both(&c, &a)\n    print(f\"{n}\")\n",
    ] {
        let src = format!("{fns}{body}");
        assert_eq!(view_codes(&src), ["E402"], "{body}");
    }
    let ok = format!(
        "{fns}    n = both(&b, &a)\n    m = both(&a[0:1], &b)\n    print(f\"{{n}} {{m}}\")\n"
    );
    assert!(view_codes(&ok).is_empty(), "{:?}", view_codes(&ok));
    // #3171: a plain alias of one part keeps that part, while its source still holds only it.
    let alias = format!("{fns}    c = a\n    n = both(&c, &b)\n    print(f\"{{n}}\")\n");
    assert!(view_codes(&alias).is_empty(), "{:?}", view_codes(&alias));
    let moved = format!("{fns}    c = a\n    a = b\n    n = both(&c, &b)\n    print(f\"{{n}}\")\n");
    assert!(
        view_codes(&moved).contains(&"E402".to_owned()),
        "{:?}",
        view_codes(&moved)
    );
    // #3171: a part of a part lies in both, so it is apart from the other part of each, and
    // still overlaps the part it was split from and anything that may be its sibling.
    let nested = format!(
        "{fns}    c, d = halves(&a, 1)\n    n = both(&c, &d)\n    m = both(&c, &b)\n\
         \x20   e, f = (c[:1], c[1:])\n    k = both(&e, &f)\n    j = both(&f, &d)\n\
         \x20   print(f\"{{n}} {{m}} {{k}} {{j}}\")\n"
    );
    assert!(view_codes(&nested).is_empty(), "{:?}", view_codes(&nested));
    for body in [
        "    c, d = halves(&a, 1)\n    n = both(&c, &a)\n    print(f\"{n}\")\n",
        "    c, d = halves(&a, 1)\n    e = c if flag else d\n    n = both(&e, &d)\n    print(f\"{n}\")\n",
        "    c, d = halves(&a, 1)\n    n = both(&c, &xs)\n    print(f\"{n}\")\n",
    ] {
        let src = format!("{fns}{body}");
        assert!(
            view_codes(&src).contains(&"E402".to_owned()),
            "{body}: {:?}",
            view_codes(&src)
        );
    }
}

#[test]
fn the_parts_of_a_tuple_display_of_disjoint_slices_are_apart() {
    // #3169: unpacking `(m[:k], m[k:])` keeps the slices apart, as passing them directly does;
    // the display's own check still rejects overlapping elements, and `m` stays their source.
    let fns = "def both(a: MutView[int], b: MutView[int]) -> int:\n    return len(a) + len(b)\n\n";
    let ok = format!(
        "{fns}def split(m: MutView[int], k: int) -> int:\n    a, b = (m[:k], m[k:])\n\
         \x20   return both(&a, &b)\n"
    );
    assert!(view_codes(&ok).is_empty(), "{:?}", view_codes(&ok));
    for body in [
        "    a, b = (m[:k], m[k:])\n    m[0] = 5\n    return both(&a, &b)\n",
        "    a, b = (m[:k], m[k:])\n    return both(&a, &m)\n",
        "    a, b = (m[0:2], m[1:3])\n    return both(&a, &b)\n",
        "    a, b = (m, m)\n    return both(&a, &b)\n",
    ] {
        let src = format!("{fns}def f(m: MutView[int], k: int) -> int:\n{body}");
        assert_eq!(view_codes(&src), ["E402"], "{body}");
    }
}

#[test]
fn yan_reports_the_same_view_holes() {
    // #2454 and #3079 in Yan: the surfaces share one borrow analysis.
    let codes = |src: &str| -> Vec<String> {
        let (ast, d) = yan_yn::parse("t.yn", src);
        assert!(d.is_empty(), "{d:?}");
        let (h, _) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
        let (m, d) = elaborate("t.yn", src, &h, Options::default()).expect("supported");
        let checked = yan_check::check_after("t.yn", src, &m, false, &d);
        d.into_iter()
            .chain(checked)
            .map(|d| d.code)
            .filter(|c| c == "E402" || c == "E414")
            .collect()
    };
    let tok = "type Tok = { text: View[int], kind: int }\n\n";
    assert_eq!(
        codes(&format!(
            "{tok}fill(var out: List[Tok]) =\n  let xs = [1, 2, 3]\n  out.append(Tok(text: xs, kind: 1))\n"
        )),
        ["E414"]
    );
    assert_eq!(
        codes(
            "leak(p: View[int]) -> (View[int], int) from p =\n  let xs = [1, 2, 3]\n  (xs, p.len())\n"
        ),
        ["E414"]
    );
    let fns = "tail(m: MutView[int]) -> MutView[int] from m = m[1..]\n\n\
               look(v: View[int]) -> View[int] from v = v\n\n\
               halves(m: MutView[int], k: int) -> (MutView[int], MutView[int]) from m = (m[..k], m[k..])\n\n";
    assert_eq!(
        codes(&format!(
            "{fns}f() -> int =\n  var xs = [1, 2, 3, 4]\n  let (a, b) = (tail(&xs), look(xs))\n  a.len() + b.len()\n"
        )),
        ["E402"]
    );
    assert_eq!(
        codes(&format!(
            "{fns}f() -> int =\n  var xs = [1, 2, 3, 4]\n  let (a, b) = halves(&xs, 2)\n  xs = [9]\n  a.len()\n"
        )),
        ["E402"]
    );
    let ok = format!(
        "{fns}f() -> int =\n  var xs = [1, 2, 3, 4]\n  let (a, b) = halves(&xs, 2)\n  a[0] = b[0]\n  a.len()\n"
    );
    assert!(codes(&ok).is_empty(), "{:?}", codes(&ok));
}

#[test]
fn a_wildcard_discards_a_value_on_purpose_in_both_surfaces() {
    // #2680: `_ = f()` and Yan's `let _ = f()` discard on purpose (8.1, R374): no E312, the
    // call still runs, and raise prints the `_ =` back. A bare call statement stays E312.
    let yag = "def noisy(x: int) -> int uses io:\n    io.print(f\"noisy {x}\")\n    return x * 2\n\n\
               def words(n: int) -> list[str] uses io:\n    io.print(f\"words {n}\")\n    return [\"w\"]\n\n\
               pub def main() uses io:\n    _ = noisy(1)\n    _ = words(2)\n    v = noisy(3)\n\
               \x20   _ = v\n    _ = 1 + 2\n";
    assert_eq!(run(yag), "noisy 1\nwords 2\nnoisy 3\n");
    assert_eq!(raised(yag), yag);
    let bare = "def half(x: int) -> int:\n    return x // 2\n\ndef f():\n    half(0)\n";
    let codes: Vec<String> = lower(bare).1.into_iter().map(|d| d.code).collect();
    assert_eq!(codes, ["E312"]);
    // A discarded `?` is a discarded result too; the elaborator says so before the check does
    // (#3824 item 3).
    let tried = "def g() -> int fail str:\n    fail \"x\"\n\n\
                 def f() -> int fail str:\n    g()?\n    return 0\n";
    let codes: Vec<String> = lower(tried).1.into_iter().map(|d| d.code).collect();
    assert_eq!(codes, ["E312"]);

    let yn = "noisy(x: int) -> int uses io =\n  io.print(\"noisy \\(x)\")\n  x * 2\n\n\
              main() uses io =\n  let _ = noisy(1)\n  let v = noisy(2)\n  let _ = v\n\
              \x20 let _: int = noisy(3)\n";
    let (ast, d) = yan_yn::parse("t.yn", yn);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", yn, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let (m, d) = elaborate("t.yn", yn, &h, Options::default()).expect("supported");
    assert!(d.is_empty(), "{d:?}");
    let checked = yan_check::check("t.yn", yn, &m);
    assert!(checked.is_empty(), "{checked:?}\n{}", yan_core::print(&m));
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "noisy 1\nnoisy 2\nnoisy 3\n"
    );
}

#[test]
fn a_parallel_assignment_of_owned_values_raises_as_written() {
    // #2704: elaboration stores a value that is not copy as `move _tN`; raise takes that as a
    // store of the snapshot, so the `Parallel` mark is used, and the bare raise keeps the
    // snapshots: a swap, never two moves.
    let src = "pub def main() uses io:\n    x = \"x\".upper()\n    y = \"y\".upper()\n\
               \x20   x, y = y, x\n    io.print(f\"{x} {y}\")\n    b, c = x, y\n\
               \x20   io.print(f\"{b} {c}\")\n";
    assert_eq!(run(src), "Y X\nY X\n");
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
    assert_eq!(run(&raised(src)), "Y X\nY X\n");
}

#[test]
fn a_parallel_assignment_of_an_fstring_raises_bare_to_the_same_hash() {
    // #2716: an f-string printed into a name elaborates through one more temporary, so the bare
    // raise folds an operand temporary read only by its snapshot or by the next link of its
    // concatenation chain (the single-use fold), and the item hashes match (law 1's bare
    // companion, RFC 0034 D7); the marked raise is exact.
    let src = "pub def main() uses io:\n    x = \"x\".upper()\n    y = \"y\".upper()\n\
               \x20   x, y = y + \"a\", x\n    io.print(f\"{x} {y}\")\n\
               \x20   x, y = f\"<{y}>\", x + \"!\"\n    io.print(f\"{x} {y}\")\n";
    assert_eq!(run(src), "Ya X\n<X> Ya!\n");
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
    let bare = raised(src);
    assert_eq!(run(&bare), "Ya X\n<X> Ya!\n");
    let hashes = |src: &str| {
        yan_core::hash::hash_module(&lower(src).0)
            .unwrap()
            .into_iter()
            .map(|h| (h.key, format!("{:?} {:?}", h.salted, h.identity)))
            .collect::<Vec<_>>()
    };
    assert_eq!(hashes(&bare), hashes(src), "{bare}");
}

#[test]
fn a_named_tuple_unpacks_as_a_tuple_target() {
    // #2705: `a, b = t` of a local or a parameter raises as the tuple target, not through the
    // component temporaries, with or without marks.
    let src = "def pair() -> tuple[int, int]:\n    return 1, 2\n\n\
               def join(t: tuple[str, str]) -> str:\n    a, b = t\n    return a + b\n\n\
               pub def main() uses io:\n    t = pair()\n    a, b = t\n    c, _ = t\n\
               \x20   s = join((\"v\", \"w\"))\n    io.print(f\"{a} {b} {c} {t[1]} {s}\")\n";
    assert_eq!(run(src), "1 2 1 2 vw\n");
    assert_eq!(raised(src), src);
    let (text, unused) = raised_marked(src);
    assert_eq!(text, src);
    assert!(unused.is_empty(), "{unused:?}");
}

#[test]
fn a_wildcard_reads_a_place_and_moves_nothing_in_both_surfaces() {
    // #2694: `_ = place` reads an owned local, a field or an element and moves nothing (4.2), so
    // each stays usable after it, and `_ = d[k]` keeps its `_ =` through raise. #2693: a `_`
    // tuple component is a discard in both surfaces and raises back as `_`, never as a
    // temporary.
    let yag = "class P:\n    name: str\n    age: int\n\n\
               def pair() -> tuple[int, str]:\n    return 1, \"w\".upper()\n\n\
               pub def main() uses io:\n    xs = [\"a\".upper()]\n    _ = xs\n    _ = xs[0]\n\
               \x20   p = P(name=\"ann\".upper(), age=3)\n    _ = p.name\n\
               \x20   _, b = pair()\n    c, _ = pair()\n\
               \x20   io.print(f\"{len(xs)} {xs[0]} {p.name} {b} {c}\")\n";
    assert_eq!(run(yag), "1 A ANN W 1\n");
    assert_eq!(raised(yag), yag);
    // The component `_` leaves in a local tuple is read in place, not moved out.
    let local = "def pair() -> tuple[str, str]:\n    return \"v\".upper(), \"w\".upper()\n\n\
                 pub def main() uses io:\n    t = pair()\n    a, _ = t\n    io.print(f\"{a} {t[1]}\")\n";
    assert_eq!(run(local), "V W\n");
    let keyed = "pub def main() uses io:\n    d = {\"k\": \"v\".upper()}\n    _ = d[\"k\"]\n\
                 \x20   io.print(f\"{len(d)}\")\n";
    assert_eq!(raised(keyed), keyed);
    // A discard is a read, so a move before it is not a last use (E413), as for any read.
    let moved = "def eat(take s: str) -> int:\n    return s.char_count()\n\n\
                 pub def main() uses io:\n    s = \"s\".upper()\n    io.print(f\"{eat(s)}\")\n    _ = s\n";
    assert_eq!(codes(moved), ["E413"]);

    let yn = "type P = { name: str, age: int }\n\n\
              pair() -> (int, str) = (1, \"w\".upper())\n\n\
              main() uses io =\n  let xs = [\"a\".upper()]\n  let _ = xs\n\
              \x20 let p = P(name: \"ann\".upper(), age: 3)\n  let _ = p.name\n\
              \x20 let (a, _) = pair()\n  let (_, b) = pair()\n\
              \x20 io.print(\"\\(len(xs)) \\(p.name) \\(a) \\(b)\")\n";
    assert_eq!(run_yn(yn), "1 ANN 1 W\n");
}

/// `-x` and `abs(x)` take every signed integer width, and `-x` raises back as written; on an
/// unsigned type both stay E201 (#2935).
#[test]
fn negation_and_abs_take_every_signed_width() {
    let ok = "\
pub def main() uses io:
    a: int8 = 5
    b: int16 = -6
    c: int32 = 7
    d: int128 = -8
    io.print(-a)
    io.print(-d)
    io.print(abs(a))
    io.print(abs(b))
    io.print(abs(c))
    io.print(abs(d))
";
    assert!(codes(ok).is_empty(), "{:?}", codes(ok));
    let neg = "\
pub def main() uses io:
    a: int8 = 5
    d: int128 = 7
    io.print(-a)
    io.print(-d)
";
    let (text, unused) = raised_marked(neg);
    assert_eq!(text, neg);
    assert!(unused.is_empty(), "{unused:?}");
    // `-u` has no value in an unsigned type; `abs(v)` is `v` (#2946).
    let unsigned = "def f(u: uint8) -> uint8:\n    return -u\n\ndef g(v: uint32) -> uint32:\n    return abs(v)\n";
    assert_eq!(codes(unsigned), ["E201"]);
}

#[test]
fn a_function_of_the_module_hides_the_prelude_function_of_its_name() {
    // #2361: the module's own `abs` is called, not the prelude intrinsic.
    let src = "def abs(x: int) -> int:\n    return x + 100\n\n\
               pub def main() uses io:\n    io.print(str(abs(-3)))\n";
    assert_eq!(run(src), "97\n");
}

#[test]
fn abs_of_an_unsigned_integer_is_the_value() {
    // #2946: `abs[T: Num]` admits every unsigned type, and `abs(x)` of one is `x`.
    let src = "pub def main() uses io:\n    a: uint8 = 255\n    c: uint64 = 18446744073709551615\n\
               \x20   d: uint128 = 340282366920938463463374607431768211455\n\
               \x20   io.print(f\"{abs(a)} {abs(c)} {abs(d)}\")\n";
    assert_eq!(
        run(src),
        "255 18446744073709551615 340282366920938463463374607431768211455\n"
    );
}

#[test]
fn an_integer_literal_pattern_takes_a_sized_scrutinee_type() {
    // #2937: the literal is checked against the scrutinee's range and compared at its type.
    let src = "def f(x: uint8) -> str:\n    match x:\n        case 5:\n            return \"five\"\n\
               \x20       case 255:\n            return \"max\"\n        case _:\n            return \"other\"\n\n\
               def g(x: uint128) -> str:\n    match x:\n\
               \x20       case 340282366920938463463374607431768211455:\n            return \"max\"\n\
               \x20       case _:\n            return \"other\"\n\n\
               pub def main() uses io:\n    a: uint8 = 5\n    b: uint8 = 255\n\
               \x20   c: uint128 = 340282366920938463463374607431768211455\n    d: uint128 = 1\n\
               \x20   io.print(f\"{f(a)} {f(b)} {g(c)} {g(d)}\")\n";
    assert_eq!(run(src), "five max max other\n");
    let out = |lit: &str| {
        let src = format!(
            "pub def main() uses io:\n    x: uint8 = 5\n    match x:\n        case {lit}:\n\
             \x20           io.print(\"a\")\n        case _:\n            io.print(\"b\")\n"
        );
        codes(&src)
    };
    assert_eq!(out("256"), ["E201"]);
    assert_eq!(out("-1"), ["E201"]);
    assert!(out("0").is_empty());
}

#[test]
fn a_std_sum_named_through_its_module_is_the_sum_in_types_and_patterns() {
    // `math.FpClass` and `math.Round` as types, `case math.PositiveZero():` as a pattern, as the
    // bare names and as `math.NearestEven()` in an expression already are (R852, #2913).
    let src = concat!(
        "def name(c: math.FpClass) -> str:\n    match c:\n",
        "        case math.PositiveZero():\n            return \"pz\"\n",
        "        case NegativeZero():\n            return \"nz\"\n",
        "        case SignalingNan():\n            return \"other\"\n        case math.QuietNan():\n            return \"other\"\n        case NegativeInfinity():\n            return \"other\"\n        case math.NegativeNormal():\n            return \"other\"\n        case NegativeSubnormal():\n            return \"other\"\n        case math.PositiveSubnormal():\n            return \"other\"\n        case PositiveNormal():\n            return \"other\"\n        case math.PositiveInfinity():\n            return \"other\"\n",
        "\ndef mode(r: math.Round) -> int:\n    match r:\n",
        "        case math.NearestEven():\n            return 1\n",
        "        case Up():\n            return 2\n        case math.Down():\n            return 3\n",
        "        case TowardZero():\n            return 4\n\n",
        "pub def main() uses io:\n    k: math.FpClass = math.fp_class(-0.0)\n    io.print(f\"{name(math.fp_class(0.0))} {name(k)} {name(math.fp_class(1.0))} {mode(math.NearestEven())}\")\n",
    );
    let (m, d) = lower(src);
    assert!(d.is_empty(), "{d:?}");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(String::from_utf8(out).unwrap(), "pz nz other 1\n");
}

#[test]
fn a_call_argument_diagnostic_spans_the_whole_argument() {
    let src = "def both(a: MutView[int], b: MutView[int]) -> int:\n    return len(a) + len(b)\n\n\
               def f() -> int:\n    xs = [1, 2, 3, 4]\n    return both(&xs[0:2], &xs[1:3])\n";
    let (m, d) = lower(src);
    let d = yan_check::check_after("t.yag", src, &m, false, &d);
    let e402: Vec<_> = d.iter().filter(|d| d.code == "E402").collect();
    assert_eq!(e402.len(), 1, "{d:?}");
    let s = e402[0].span;
    assert_eq!((s.line, s.col, s.end_line, s.end_col), (6, 27, 6, 35));
}

#[test]
fn comprehension_elements_that_keep_a_view_lent_for_writing_overlap() {
    // Each iteration of `[tail(&xs) for ...]` keeps a `MutView` of `xs` in the list, so the
    // elements overlap (4.5, #3164); an element that keeps no view, or only reads, does not.
    let fns = "def tail(xs: MutView[int]) -> MutView[int] from xs:\n    return xs[1:]\n\n\
               def peek(xs: View[int]) -> View[int] from xs:\n    return xs[1:]\n\n";
    let src = format!(
        "{fns}def f(var xs: List[int]) -> int:\n\
         \x20   vs = [tail(&xs) for _ in range(2)]\n    return len(vs)\n"
    );
    assert_eq!(view_codes(&src), ["E402"], "{src}");
    for elem in ["len(tail(&xs))", "peek(xs)"] {
        let src = format!(
            "{fns}def f(var xs: List[int]) -> int:\n\
             \x20   vs = [{elem} for _ in range(2)]\n    return len(vs)\n"
        );
        assert!(view_codes(&src).is_empty(), "{src}");
    }
}

#[test]
fn an_int_use_of_a_find_result_names_byte_offset() {
    let src = "\
def f(s: str) -> int:
    return 2 ** s.find(\":\")

def g(s: str) -> int:
    return 1 << s.find(\":\")

def h(s: str, b: bigint) -> bigint:
    return b ** s.find(\":\")

def k(s: str, x: int32) -> int32:
    return x << s.find(\":\")

def m(s: str, b: bigint) -> bigint:
    return b << s.find(\":\")

def n(s: str) -> float:
    return 2.0 ** s.find(\":\")

def q(s: str, n: int32) -> bool:
    return s.find(\":\") == n

def r(s: str) -> int:
    return -s.find(\":\")

def t(s: str) -> int:
    return ~s.find(\":\")

def u(s: str) -> int:
    return +s.find(\":\")

def v(s: str) -> str:
    return \"ab\" * s.find(\":\")

def w(s: str) -> str:
    return \"ab\" * s.start()

def x(s: str) -> int:
    return int(s.find(\":\"))

def y(s: str) -> int32:
    return checked_as[int32](s.find(\":\"))

def z(s: str) -> int8 | None:
    return try_as[int8](s.start())

def a(s: str) -> bigint:
    return bigint(s.start())

def b(s: str) -> float:
    return float(s.find(\":\"))

def c(s: str) -> int:
    return widen(s.start())

def d(s: str) -> int:
    return abs(s.start())

def e(s: str) -> int:
    i = s.start()
    return i << i
";
    let d = lower(src).1;
    assert_eq!(d.len(), 20, "{d:?}");
    for d in &d {
        assert_eq!(d.code, "E201", "{d:?}");
        assert!(
            d.notes
                .iter()
                .any(|n| n.contains("byte_offset()") && n.contains("index_at_char(")),
            "{d:?}"
        );
    }
}

#[test]
fn unary_plus_takes_a_number() {
    let src = "\
def f(x: int) -> int:
    return +x

def g(s: str) -> str:
    return +s

def h(y: float) -> float:
    return +y

def k[T: Num](z: T) -> T:
    return +z

def m(c: bool, o: int | None) -> int | None:
    x: int | None = +(1 if c else 2)
    _ = x
    return +o
";
    let d = lower(src).1;
    let e: Vec<_> = d
        .iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code.as_str(), d.span.line))
        .collect();
    assert_eq!(e, [("E201", 5), ("E201", 16)], "{d:?}");
}

#[test]
fn a_question_mark_lowered_to_a_match_checks_the_failure_injects() {
    let src = "def f(var x: int) -> int fail str:
    x = 1
    fail \"no\"

def g() -> int fail int:
    xs = [0]
    return f(&xs[0])?

def h(r: Result[int, str]) -> int fail int:
    return r?

def k(r: Result[int, str]) -> int fail int | str:
    return r?
";
    let d = lower(src).1;
    let e: Vec<_> = d
        .iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code.as_str(), d.span.line))
        .collect();
    assert_eq!(e, [("E310", 7), ("E310", 10)], "{d:?}");
}

#[test]
fn a_slice_end_takes_its_type_from_the_slice_unless_a_fallback_may_be_a_str_index() {
    let src = "\
def opt(n: int) -> int | None:
    if n > 0:
        return n
    return None

def absent[T]() -> T | None:
    return None

def f(s: str) -> str:
    return s[:(opt(2) else None)] + s[:absent()] + s[:(s.find(\"l\") else s.end())]

def h(s: str) -> str:
    _ = s[(opt(1) else 0)]
    return s[:(opt(0) else opt(2))]

def g(s: str) -> str:
    v = s.view()
    _ = v[:absent()]
    return s
";
    let d = lower(src).1;
    assert!(d.iter().all(|d| !d.code.starts_with('E')), "{d:?}");
}

#[test]
fn a_str_index_first_arm_types_a_generic_second_arm() {
    let src = "\
def index[T]() -> T:
    unreachable

def f(s: str, c: bool) -> str:
    return s[:(s.end() if c else index())]

def g(s: str, c: bool) -> char:
    return s[s.start() if c else index()]

def h(s: str, a: bool, b: bool) -> char:
    return s[s.start() if a else (index() if b else s.end())]

def k(s: str, a: bool, b: bool) -> str:
    return s[:(s.end() if a else (index() if b else s.start()))]
";
    let d = lower(src).1;
    assert!(d.iter().all(|d| !d.code.starts_with('E')), "{d:?}");
}

#[test]
fn a_sentinel_test_reads_any_integer_spelling_and_a_narrowed_find_result() {
    let src = "\
def f(s: str) -> bool:
    i = s.find(\"x\")
    return i >= 0x0 and i != -1

def g(s: str) -> bool:
    return s.find(\"x\") == -0b1

def h(s: str) -> bool:
    j = s.start()
    return j >= 0
";
    let d = lower(src).1;
    let codes: Vec<_> = d.iter().map(|d| (d.code.as_str(), d.span.line)).collect();
    assert_eq!(
        codes,
        [("N62", 3), ("N62", 3), ("N62", 6), ("E201", 10)],
        "{d:?}"
    );
    // The second test is on `i` narrowed by the first, where `is not None` does not apply.
    assert!(d[0].message.contains("reads as `is not None`"), "{d:?}");
    assert!(d[1].message.contains("is always `True`"), "{d:?}");
}

#[test]
fn a_conditional_slice_end_checks_its_first_arm() {
    let src = "\
def f(s: str, c: bool) -> str:
    return s[:(\"xx\" if c else 2)]
";
    let d = lower(src).1;
    let errs: Vec<_> = d.iter().filter(|d| d.code.starts_with('E')).collect();
    assert_eq!(errs.len(), 1, "{d:?}");
    assert_eq!(errs[0].code, "E201");
}

#[test]
fn a_loop_that_rebinds_a_name_tests_it_again_each_iteration() {
    let src = "\
def g(s: str) -> int:
    var i = s.find(\"a\")
    var n = 0
    if i is not None:
        while i is not None:
            n += 1
            i = s.find(\"z\")
        for _ in range(3):
            if i is None:
                n += 10
            i = s.find(\"a\")
    return n

pub def main() uses io:
    io.print(g(\"a\"))
";
    assert_eq!(run(src), "11\n");
}

#[test]
fn a_name_a_loop_binds_anew_keeps_the_outer_narrowing() {
    let errs = |src: &str| -> Vec<(String, u32)> {
        lower(src)
            .1
            .iter()
            .filter(|d| d.code.starts_with('E'))
            .map(|d| (d.code.clone(), d.span.line))
            .collect()
    };
    // No `break` ends the outer loop, so a write taken for the outer `i` would reach its
    // next iteration.
    let src = "\
def f(s: str) -> str:
    i = s.find(\":\")
    if i >= 0:
        for _ in range(2):
            for i in range(1):
                i = i + 1
        return s[i:]
    return \"\"
";
    assert_eq!(errs(src), [], "{:?}", lower(src).1);
}

#[test]
fn an_elif_condition_write_does_not_reach_an_earlier_arm() {
    // Only the first arm reaches the next iteration, before the `elif` condition rebinds `n`.
    let src = "\
def bump(var k: int) -> bool:
    k = k + 1
    return True

def f(p: int | None, c: bool) -> int:
    var n = p
    if n is not None:
        for _ in range(2):
            r = n + 1
            if c:
                continue
            elif bump(&n):
                return r
            else:
                return r
    return 0
";
    assert_eq!(e_codes(src), Vec::<String>::new());
}

#[test]
fn a_while_false_body_rebinds_nothing() {
    let src = "\
def f(s: str) -> str:
    var i = s.find(\":\")
    if i is not None:
        var r = \"\"
        for _ in range(2):
            r = s[i:]
            while False:
                i = s.find(\"a\")
        return r
    return \"\"
";
    assert_eq!(e_codes(src), Vec::<String>::new());
}

#[test]
fn a_comprehension_or_lambda_name_lent_in_a_loop_keeps_the_outer_narrowing() {
    let src = "\
def bump(var n: int) -> int:
    n += 1
    return n

def f(s: str, c: bool) -> str:
    i = s.find(\":\")
    if i >= 0:
        while c:
            _ = [bump(&i) for i in range(1)]
        return s[i:]
    return \"\"
";
    let e: Vec<_> = lower(src)
        .1
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .collect();
    assert!(e.is_empty(), "{e:?}");
    // The comprehension's iterable is in the outer scope: a write there ends the narrowing.
    let src = "\
def bump(var n: int) -> int:
    n += 1
    return n

def f(s: str, c: bool) -> str:
    i = s.find(\":\")
    if i >= 0:
        while c:
            _ = [0 for j in range(bump(&i))]
        return s[i:]
    return \"\"
";
    let e: Vec<_> = lower(src)
        .1
        .iter()
        .map(|d| (d.code.clone(), d.span.line))
        .collect();
    assert!(e.contains(&("E201".to_owned(), 10)), "{e:?}");
}

#[test]
fn a_lending_failing_call_stored_as_a_result_copies_back_first() {
    let src = "\
def change(var x: int) -> int fail str:
    x = x + 1
    return 9

def h() -> int fail str:
    p: int | None = 1
    n = 0
    if p is not None:
        r: Result[int, str] = change(&p)
        n = r?
    return n * 10 + (p else 0)

pub def main() uses io:
    print(h() else 0)
";
    assert_eq!(run(src), "92\n");
}

#[test]
fn a_lent_narrowed_optional_is_copied_back_when_the_call_fails() {
    let src = "\
def change(var x: int, bad: bool) -> int fail str:
    x = x + 1
    if bad:
        fail \"no\"
    return 9

def h(bad: bool) -> int:
    p: int | None = 1
    n = 0
    if p is not None:
        r: Result[int, str] = change(&p, bad)
        match r:
            case Ok(value=v):
                n = v
            case Err(error=e):
                n = 5
    return n * 10 + (p else 0)

pub def main() uses io:
    print(h(False))
    print(h(True))
";
    assert_eq!(run(src), "92\n52\n");
}

/// `src` lowered without errors, notes and warnings allowed, and run on the interpreter.
fn run_lenient(src: &str) -> String {
    let (m, d) = lower(src);
    assert!(d.iter().all(|d| !d.code.starts_with('E')), "{d:?}");
    let mut out = Vec::new();
    let status = yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(status, 0, "exit status");
    String::from_utf8(out).expect("utf-8")
}

#[test]
fn an_inline_else_continue_carries_a_write_to_the_loop_test() {
    let src = "\
def again() -> int | None:
    return None

def f(s: str) -> int:
    i = s.find(\":\")
    if i >= 0:
        while i >= 0:
            i = s.find(\"missing\")
            u = again() else continue
            return u
    return 7

pub def main() uses io:
    print(f(\":\"))
";
    assert_eq!(run_lenient(src), "7\n");
}

#[test]
fn a_write_followed_by_returns_on_every_branch_keeps_the_loop_narrowing() {
    let src = "\
def f(m: int | None, go: bool, choice: bool) -> int:
    var n = m
    if n is not None:
        while go:
            result = n + 1
            n = None
            if choice:
                return result
            else:
                return result + 1
    return 0

pub def main() uses io:
    print(f(1, True, True))
    print(f(1, True, False))
";
    assert_eq!(run_lenient(src), "2\n3\n");
}

#[test]
fn a_conditional_expression_narrows_its_arms() {
    let src = "\
def at(s: str) -> char:
    i = s.find(\"x\")
    return s[i] if i >= 0 else '?'

def key(s: str) -> char:
    i = s.find(\"x\")
    return s[i if i >= 0 else s.start()]

def end(s: str) -> str:
    i = s.find(\"x\")
    return s[:(i if i >= 0 else s.end())]

pub def main() uses io:
    print(at(\"axb\"))
    print(at(\"ab\"))
    print(key(\"axb\"))
    print(end(\"axb\"))
    print(end(\"ab\"))
";
    assert_eq!(run_lenient(src), "x\n?\nx\na\nab\n");
}

#[test]
fn strict_nested_conditional_index_in_error_is_only_e201() {
    let src = "\
def char(s: str, a: bool, b: bool) -> str:
    return s[0 if a else (0 if b else s.find(\"x\"))]

def end(s: str, a: bool, b: bool) -> str:
    return s[:(0 if a else (0 if b else s.find(\"x\")))]
";
    let (m, _) = yan_yag::parse("t.yag", src, true);
    let strict = Options {
        strict: true,
        ..Options::default()
    };
    let (_, d) = elaborate("t.yag", src, &m.expect("parses"), strict).expect("supported");
    let codes: Vec<_> = d.iter().map(|d| (d.code.as_str(), d.span.line)).collect();
    assert_eq!(codes, [("E201", 2), ("E201", 5)], "{d:?}");
}

#[test]
fn a_method_that_writes_a_slice_receiver_is_e403() {
    let src = "\
def append(var xs: list[int], x: int):
    xs[0] = x

pub def main() uses io:
    xs = [1, 2]
    xs[:].append(1)
    print(xs[0])
";
    let (_, d) = lower(src);
    assert!(
        d.iter().any(|d| d.code == "E403" && d.span.line == 6),
        "{d:?}"
    );
}

#[test]
fn a_str_index_in_a_shift_or_bit_operator_gets_the_note() {
    let src = "\
def shift(n: int | None, s: str) -> int:
    return n << s.start()

def bits(s: str) -> int:
    return s.start() & s.end()
";
    let (_, d) = lower(src);
    let note = yan_diag::message("E201.str_index_int", &[]);
    let lines: Vec<_> = d
        .iter()
        .filter(|d| d.code == "E201" && d.notes.contains(&note))
        .map(|d| d.span.line)
        .collect();
    assert_eq!(lines, [2, 5], "{d:?}");
}

#[test]
fn a_nullary_variant_arm_does_not_hide_a_write_of_the_same_name() {
    let src = "\
type State = Ready() | Waiting()

def f(s: str, state: State) -> str:
    Ready = s.find(\"x\")
    if Ready is None:
        return \"\"
    else:
        match state:
            case Ready:
                Ready = s.find(\"z\")
            case Waiting:
                pass
    return s[Ready:]
";
    let e: Vec<_> = lower(src)
        .1
        .iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code.clone(), d.span.line))
        .collect();
    assert_eq!(e, [("E201".to_owned(), 13)], "{e:?}");
    let src = "\
type State = Ready() | Waiting()

def f(s: str, state: State) -> str:
    Ready = s.find(\"x\")
    while Ready is not None:
        match state:
            case Waiting:
                return s[Ready:]
            case Ready:
                Ready = s.find(\"z\")
    return \"none\"

pub def main() uses io:
    print(f(\"xabc\", Ready()))
    print(f(\"xabc\", Waiting()))
";
    assert_eq!(run_lenient(src), "none\nxabc\n");
}

#[test]
fn a_continue_after_a_write_carries_it_to_the_loop_test() {
    let src = "\
def g(s: str, again: bool) -> int:
    i = s.find(\":\")
    if i is not None:
        while i is not None:
            i = s.find(\"missing\")
            if again:
                continue
            return 0
    return 7

pub def main() uses io:
    print(g(\":\", True))
    print(g(\":\", False))
";
    assert_eq!(run_lenient(src), "7\n0\n");
}

#[test]
fn a_view_slice_where_a_str_is_wanted_is_owned() {
    let src = "\
def own(v: StrView) -> str:
    return v[v.start():v.end()]

def cp(v: StrView) -> str:
    return v[v.start():].copy()

def upper(n: int) -> int:
    return n

def up(v: StrView) -> str:
    return v[v.start():].upper()

pub def main() uses io:
    s = \"abc\"
    print(own(s.view()))
    print(cp(s.view()))
    print(up(s.view()))
    print(upper(2))
";
    assert_eq!(run_lenient(src), "abc\nabc\nABC\n2\n");
}

#[test]
fn a_lent_place_keeps_the_write_of_a_call_that_then_fails() {
    let src = "\
def change(var x: int) -> int fail str:
    x = x + 1
    fail \"no\"

def h(var xs: list[int]) -> int fail str:
    return change(&xs[0])?

pub def main() uses io:
    xs = [1, 5]
    r = h(&xs) else e -> -1
    print(f\"{r} {xs[0]}\")
";
    assert_eq!(run_lenient(src), "-1 2\n");
}

#[test]
fn a_loop_write_that_cannot_reach_the_next_iteration_keeps_the_narrowing() {
    let errs = |src: &str| -> Vec<(String, u32)> {
        lower(src)
            .1
            .iter()
            .filter(|d| d.code.starts_with('E'))
            .map(|d| (d.code.clone(), d.span.line))
            .collect()
    };
    let src = "\
def f(n0: int | None, go: bool) -> int:
    n = n0
    if n is not None:
        while go:
            result = n + 1
            n = None
            return result
    return 0
";
    assert_eq!(errs(src), [], "{:?}", lower(src).1);
    // Through its `continue` the write reaches the next iteration.
    let src = "\
def f(n0: int | None, go: bool) -> int:
    n = n0
    if n is not None:
        while go:
            result = n + 1
            if go:
                n = None
                continue
            return result
    return 0
";
    assert_eq!(errs(src), [("E201".into(), 5)], "{:?}", lower(src).1);
    // A `case` binds its pattern's names anew in its arm.
    let src = "\
def bump(var x: int):
    x += 1

def f(o: int | None, q: int | None, c: bool) -> int:
    p = o
    if p is not None:
        while c:
            match q:
                case Some(p):
                    bump(&p)
                case None:
                    pass
            break
        return p
    return 0
";
    assert_eq!(errs(src), [], "{:?}", lower(src).1);
}

#[test]
fn a_loop_reads_a_case_name_spelled_like_a_variant_by_the_type_it_meets() {
    // #3491: the loop scan reads a bare pattern name as `match` lowering does, by the type the
    // pattern meets: at `int`, `Ready` binds anew in its arm (R1466), so its write leaves the
    // outer `Ready` narrowed.
    let errs = |src: &str| -> Vec<(String, u32)> {
        lower(src)
            .1
            .iter()
            .filter(|d| d.code.starts_with('E'))
            .map(|d| (d.code.clone(), d.span.line))
            .collect()
    };
    let src = "\
type State = Ready() | Idle()

def f(o: int | None, q: int | None) -> int:
    Ready = o
    if Ready is not None:
        for i in range(2):
            match q:
                case Some(Ready):
                    Ready = 6
                case None:
                    pass
        return Ready
    return 0
";
    assert_eq!(errs(src), [], "{:?}", lower(src).1);
    // A write to the outer name that reaches the next iteration still ends the narrowing.
    let src = "\
type State = Ready() | Idle()

def f(o: int | None, q: int | None) -> int:
    Ready = o
    if Ready is not None:
        for i in range(2):
            match q:
                case Some(Ready):
                    Ready = 6
                case None:
                    pass
            Ready = None
        return Ready
    return 0
";
    assert_eq!(errs(src), [("E201".into(), 13)], "{:?}", lower(src).1);
    // At `State` the name tests for the variant, so the arm writes the outer name.
    let src = "\
type State = Ready() | Idle()

def f(o: int | None, s: State) -> int:
    Ready = o
    if Ready is not None:
        for i in range(2):
            match s:
                case Ready:
                    Ready = None
                case Idle():
                    pass
        return Ready
    return 0
";
    assert_eq!(errs(src), [("E201".into(), 12)], "{:?}", lower(src).1);
    // Narrowed in the loop, the scrutinee meets `State`, where the name is a test, though at
    // its declared `State | None` it would bind.
    let src = "\
type State = Ready() | Idle()

def f(o: int | None, q: State | None) -> int:
    Ready = o
    if Ready is not None:
        for i in range(2):
            if q is not None:
                match q:
                    case Ready:
                        Ready = None
                    case Idle():
                        pass
        return Ready
    return 0
";
    assert_eq!(errs(src), [("E201".into(), 13)], "{:?}", lower(src).1);
    // A scrutinee the loop binds anew has no known type at the loop: a name that can be a
    // test is read as one.
    let src = "\
type State = Ready() | Idle()

def f(o: int | None, q: int | None, qs: list[State]) -> int:
    Ready = o
    if Ready is not None:
        for i in range(2):
            for q in qs:
                match q:
                    case Ready:
                        Ready = None
                    case Idle():
                        pass
        return Ready
    return 0
";
    assert_eq!(errs(src), [("E201".into(), 13)], "{:?}", lower(src).1);
}

#[test]
fn an_unread_lending_result_is_still_e311() {
    let src = "\
def change(var n: int) -> int fail str:
    n = 2
    fail \"no\"

def f():
    xs = [1]
    r: Result[int, str] = change(&xs[0])
";
    let (m, _) = lower(src);
    let d = yan_check::check("t.yag", src, &m);
    assert!(d.iter().any(|d| d.code == "E311"), "{d:?}");
}

#[test]
fn a_truth_test_of_a_str_index_is_e201_with_the_note() {
    let src = "\
def h(s: str) -> bool:
    i = s.find(\":\")
    if i >= 0 and i:
        return True
    return False
";
    let d = lower(src).1;
    let errs: Vec<_> = d
        .iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code.as_str(), d.span.line))
        .collect();
    assert_eq!(errs, [("E201", 3)], "{d:?}");
    let note = yan_diag::message("E201.str_index_int", &[]);
    assert!(
        d.iter()
            .any(|d| d.code == "E201" && d.notes.contains(&note)),
        "{d:?}"
    );
}

#[test]
fn a_double_negative_is_not_a_sentinel() {
    let src = "\
def f(s: str) -> bool:
    return s.find(\"x\") == --1
";
    let d = lower(src).1;
    assert!(d.iter().all(|d| d.code != "N62"), "{d:?}");
    assert!(
        d.iter().any(|d| d.code == "E201" && d.span.line == 2),
        "{d:?}"
    );
}

#[test]
fn an_inline_continue_in_an_inner_while_condition_keeps_the_outer_narrowing() {
    let src = "\
def probe(b: bool) -> bool | None:
    return b

def f(n0: int | None, b: bool) -> int:
    n = n0
    if n is not None:
        while True:
            result = n + 1
            n = None
            while probe(b) else continue:
                break
            return result
    return 0

pub def main() uses io:
    print(f(4, False))
";
    assert_eq!(run(src), "5\n");
}

#[test]
fn a_call_with_a_missing_argument_stores_nothing_back() {
    let src = "\
def g(var x: int, y: int) -> int:
    x = x + y
    return x

def f() -> int:
    p: int | None = 3
    if p is not None:
        g(&p)
    xs = [1]
    g(&xs[0])
    return 0
";
    let codes: Vec<(String, u32)> = lower(src)
        .1
        .iter()
        .map(|d| (d.code.clone(), d.span.line))
        .collect();
    assert_eq!(
        codes,
        [("E202".to_owned(), 8), ("E202".to_owned(), 10)],
        "{codes:?}"
    );
}

#[test]
fn a_probe_drops_the_copy_back_it_queues() {
    let src = "\
def g(var x: int, y: int) -> int:
    return x + y

def k(var a: int, w: StrView) -> StrView:
    return w

def f(v: StrView) -> StrView:
    xs = [1]
    ys = [2]
    return k(&ys[0], v[:g(&xs[0], 0):1])
";
    let d = lower(src).1;
    assert!(d.iter().all(|d| d.code != "E017"), "{d:?}");
    assert!(d.iter().any(|d| d.code == "E201"), "{d:?}");
}

#[test]
fn an_optional_inout_parameter_takes_an_optional_or_a_narrowed_name() {
    let src = "\
def clear(var p: int | None) -> bool:
    p = None
    return p is None

def clear_at(var p: StrIndex | None) -> bool:
    p = None
    return p is None

def f(s: str) -> bool:
    x = 3
    _ = clear(&x)
    p: int | None = 3
    if p is not None:
        _ = clear(&p)
    q = s.find(\"l\")
    return q is not None and clear_at(&q)

def g(s: str) -> bool:
    r = s.find(\"l\")
    return r >= 0 and clear_at(&r)

def h(s: str) -> str:
    r = s.find(\"l\")
    return s[r if r >= 0 and clear_at(&r) else s.start()]
";
    let d = lower(src).1;
    // `&x` of an `int` is narrower than the parameter; a narrowed name lends its optional
    // (R1448, RFC 0191 D3).
    let want = yan_diag::message("E201.lent_exact", &[("got", "int"), ("want", "int | None")]);
    let lines: Vec<u32> = d
        .iter()
        .filter(|d| d.code == "E201")
        .map(|d| d.span.line)
        .collect();
    assert_eq!(lines, [11], "{d:?}");
    assert!(d.iter().any(|d| d.message.contains(&want)), "{d:?}");
}

#[test]
fn an_index_or_slice_end_that_may_be_none_is_e201_in_either_mode() {
    let src = "\
def f(s: str, c: bool) -> str:
    v = s.view()
    _ = s[s.find(\"x\")]
    _ = v[:v.find(\"x\")]
    _ = s[:(s.end() if c else s.find(\"x\"))]
    _ = s[:(s.find(\"x\") if c else s.end())]
    _ = s[(s.start() if c else s.find(\"x\"))]
    return s[s.find(\"x\"):]
";
    let want = [
        ("E201", 3),
        ("E201", 4),
        ("E201", 5),
        ("E201", 6),
        ("E201", 7),
        ("E201", 8),
    ];
    let key = "E201.str_index_none";
    for strict in [false, true] {
        let (m, _) = yan_yag::parse("t.yag", src, true);
        let o = Options {
            strict,
            ..Options::default()
        };
        let (_, d) = elaborate("t.yag", src, &m.expect("parses"), o).expect("supported");
        let errs: Vec<_> = d
            .iter()
            .filter(|d| d.code.starts_with('E'))
            .map(|d| (d.code.as_str(), d.span.line))
            .collect();
        assert_eq!(errs, want, "{d:?}");
        let msg = yan_diag::message(key, &[]);
        assert!(
            d.iter()
                .filter(|d| d.code == "E201")
                .all(|d| d.message == msg),
            "{d:?}"
        );
    }
}

#[test]
fn a_view_slice_step_is_e201_before_it_is_lowered() {
    let src = "\
def f(v: StrView) -> StrView:
    return v[::(lambda x: x)]
";
    let d = lower(src).1;
    let errs: Vec<_> = d
        .iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code.as_str())
        .collect();
    assert_eq!(errs, ["E201"], "{d:?}");
    let src = "\
def f(v: StrView) -> StrView:
    return v[(lambda x: x)::1]
";
    let d = lower(src).1;
    assert!(
        d.iter().any(|d| d.code == "E201" && d.span.col == 29),
        "{d:?}"
    );
    assert!(!d.iter().any(|d| d.code == "E017"), "{d:?}");
    // `int` ends are still clamped, so still N50.
    let src = "\
def f(v: StrView) -> StrView:
    return v[1:3:1]
";
    let d = lower(src).1;
    let codes: Vec<_> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["E201", "N50"], "{d:?}");
    // An explicit `None` end is an absent one, so `v[:None:1]` is N50 as `v[::1]` is.
    for src in [
        "def f(v: StrView) -> StrView:\n    return v[:None:1]\n",
        "def f(v: StrView) -> StrView:\n    return v[::1]\n",
    ] {
        let d = lower(src).1;
        let codes: Vec<_> = d.iter().map(|d| d.code.as_str()).collect();
        assert_eq!(codes, ["E201", "N50"], "{src}: {d:?}");
    }
    // A search position is no integer end, so no N50.
    let src = "\
def f(v: StrView) -> StrView:
    return v[:v.find(\"x\"):1]
";
    let d = lower(src).1;
    let codes: Vec<_> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["E201"], "{d:?}");
}

#[test]
fn a_str_method_reads_a_view_from_any_expression() {
    let src = "\
def f(v: StrView) -> str:
    return v[v.start():].upper()
";
    let d = lower(src).1;
    assert!(!d.iter().any(|d| d.code.starts_with('E')), "{d:?}");
}

#[test]
fn only_a_write_that_reaches_the_end_of_the_branch_ends_the_narrowing_after_the_if() {
    let src = "\
def g(p: int | None, c: bool) -> int:
    if p is None:
        return 0
    else:
        if c:
            p = 5
            p = 6
        p = None
    return p

def h(p: int | None, c: bool) -> int:
    if p is None:
        return 0
    else:
        if c:
            p = None
            return 0
        while c:
            p = None
            if c:
                return 1
            else:
                return 2
    return p

def k(p: int | None, c: bool) -> int:
    if p is None:
        return 0
    else:
        while c:
            p = None
            break
    return p

def m(p: int | None, c: bool) -> int:
    if p is None:
        return 0
    else:
        while True:
            if c:
                p = None
                break
            return 1
    return p

def n(p: int | None, q: int | None, c: bool) -> int:
    if p is None:
        return 0
    else:
        if c:
            p = None
            _ = q else 0
            return 0
    return p

def o(p: int | None, q: int | None, c: bool) -> int:
    if p is None:
        return 0
    else:
        if c:
            p = None
            _ = q else 0
    return p

def t(opt: int | None, repeat: bool) -> int:
    p = opt
    if p is None:
        return 0
    else:
        if repeat:
            while True:
                p = None
                continue
    return p

def w(p: int | None, q: int | None) -> int:
    if p is None:
        return 0
    else:
        match q:
            case Some(p):
                p = 6
            case None:
                pass
    return p

def r(p: int | None, q: int | None, c: bool) -> int:
    if p is None:
        return 0
    else:
        while True:
            if c:
                p = None
                _ = q else 0
                break
            return 1
    return p

def v(p: int | None, c: bool) -> int:
    if p is None:
        return 0
    else:
        if c:
            p = None
            if True:
                return 1
    return p

def x(p: int | None, c: bool) -> int:
    if p is None:
        return 0
    else:
        while True:
            if c:
                p = None
            else:
                break
            return 1
    return p

def z(p: int | None, c: bool) -> int fail str:
    if p is None:
        return 0
    else:
        if c:
            p = None
            par:
                fail \"no\"
    return p

def q4(p: int | None) -> int:
    if p is None:
        return 0
    else:
        while True:
            par:
                p = None
                break
    return p

def q5(p: int | None, c: bool) -> int:
    if p is None:
        return 0
    else:
        while c:
            par:
                return 1
                p = None
                break
    return p
";
    let d = lower(src).1;
    // An annotated assignment to `p` assigns it (R214), so no block hides it here.
    let e: Vec<_> = d
        .iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code.as_str(), d.item.as_str()))
        .collect();
    assert_eq!(
        e,
        [
            ("E201", "g"),
            ("E201", "k"),
            ("E201", "m"),
            ("E201", "o"),
            ("E201", "r"),
            ("E201", "q4")
        ],
        "{d:?}"
    );
}

#[test]
fn an_assignment_from_a_call_writes_the_names_the_call_takes_inout() {
    let src = "\
def g(var a: int) -> int:
    a = 1
    return 0

def f(var a: int, var x: int) -> int:
    x = g(&a)
    return x
";
    let m = lower(src).0;
    let body = m
        .items
        .iter()
        .find_map(|i| match &i.kind {
            y::ItemKind::Fn(f) if f.path == ["f"] => f.body.as_ref(),
            _ => None,
        })
        .expect("f");
    let mut w = HashSet::new();
    crate::cost_proof::written(&body.stmts, &HashSet::new(), &mut w);
    assert_eq!(w, HashSet::from(["a".into(), "x".into()]));
}

#[test]
fn nested_index_fallbacks_slice_a_str_by_int_ends() {
    let mut e = "0".to_string();
    for _ in 0..5 {
        e = format!("(s[:{e}].index(\"x\") else 0)");
    }
    let src = format!("def f(s: str) -> str:\n    return s[:{e}]\n");
    let d = lower(&src).1;
    assert!(d.iter().all(|d| !d.code.starts_with('E')), "{d:?}");
}

#[test]
fn a_str_index_takes_int_context_but_for_a_conditional_or_a_fallback() {
    let src = "\
def index[T]() -> T:
    unreachable

def f(s: str, c: bool) -> char:
    if c:
        return s[index()]
    if c:
        return s[index() if c else 0]
    return s[s.start() if c else s.end()]

def g(s: str, c: bool) -> char:
    v = s.view()
    if c:
        return v[index() if c else 0]
    return v[v.start() if c else v.end()]
";
    let d = lower(src).1;
    assert!(d.iter().all(|d| !d.code.starts_with('E')), "{d:?}");
}

#[test]
fn a_type_probe_leaves_a_lambda_to_be_bound_at_its_first_call() {
    let src = "\
def get() -> int fail str:
    return 10

def f() -> bool:
    k = lambda x: x + 1
    return get() == k(1)

def g() -> bool:
    k = lambda x: x + 1
    return get() == (10 if k(1) > 0 else 20)
";
    let d = lower(src).1;
    assert!(d.iter().all(|d| !d.code.starts_with('E')), "{d:?}");
}

#[test]
fn a_std_module_call_takes_no_parameter_uses_from_a_same_named_function() {
    // `list.len(xs)` calls std, not this module's `len`, so `xs` is only read there and does
    // not overlap the view lent to `tail` (#3314); the module's own `len` still lends it.
    let src = |call: &str| {
        format!(
            "def len(c: int, v: View[int]) -> int:\n    return c\n\n\
             def tail(xs: MutView[int]) -> MutView[int] from xs:\n    return xs[1:]\n\n\
             def f(var xs: List[int]) -> int:\n    t = (tail(&xs), {call})\n    return t[1]\n"
        )
    };
    assert!(view_codes(&src("list.len(xs)")).is_empty());
    assert_eq!(view_codes(&src("len(0, xs)")), ["E402"]);
}

#[test]
fn the_statement_check_follows_a_method_that_lends_a_view() {
    // `c.part(&xs)` lends `xs` for writing as `part(c, &xs)` does, so two of them in one
    // statement overlap (4.5, #3165); a method that only views, or a second source, does not.
    let cls = "class Cut:\n    n: int\n\n\
               \x20   def part(self, xs: MutView[int]) -> MutView[int] from xs:\n\
               \x20       return xs[self.n:]\n\n\
               \x20   def look(self, xs: View[int]) -> View[int] from xs:\n\
               \x20       return xs[self.n:]\n\n";
    let f = |stmt: &str| {
        format!(
            "{cls}def f(c: Cut, var xs: List[int], var ys: List[int]) -> int:\n\
             \x20   t = {stmt}\n    return len(t[0])\n"
        )
    };
    let src = f("(c.part(&xs), c.part(&xs))");
    let (m, d) = lower(&src);
    let made = yan_check::check_after("t.yag", &src, &m, false, &d);
    let e402: Vec<_> = made.iter().filter(|d| d.code == "E402").collect();
    assert_eq!(e402.len(), 1, "{src}");
    assert!(
        e402[0].message.contains("same statement"),
        "{}",
        e402[0].message
    );
    for stmt in ["(c.look(xs), c.look(xs))", "(c.part(&xs), c.part(&ys))"] {
        let src = f(stmt);
        assert!(view_codes(&src).is_empty(), "{src}");
    }
}

#[test]
fn a_set_literal_builds_a_set_of_its_elements() {
    // `{a, b}` is a set (13.2): duplicates fold, `in` tests membership, and the element type
    // comes from the expected type when there is one; a float element is E221 (7.7).
    let src = concat!(
        "def odd(m: int) -> bool:\n    return m in {1, 3, 5, 7, 8, 10, 12}\n\n",
        "def names() -> set[str]:\n    return {\"b\", \"a\", \"b\"}\n\n",
        "pub def main() uses io:\n    s = {3, 1, 3, 2}\n",
        "    io.print(f\"{len(s)} {odd(7)} {odd(2)} {2 in s} {len(names())}\")\n",
    );
    let (m, d) = lower(src);
    assert!(d.is_empty(), "{d:?}");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(String::from_utf8(out).unwrap(), "3 True False True 2\n");
    let floats = "def f() -> int:\n    s = {1.5, 2.5}\n    return len(s)\n";
    assert!(lower(floats).1.iter().any(|d| d.code == "E221"));
}

#[test]
fn a_lambda_takes_its_types_from_its_arguments_or_where_it_is_passed() {
    // `(lambda x: ...)(n)` is typed by its arguments, and a lambda bound by `let` and passed
    // before any call by the parameter it is passed to (#3204). A lambda that captures a
    // reassigned local, or one passed where no callable type is known, stays E017.
    let src = concat!(
        "def cubes(xs: list[int]) -> list[int]:\n    return [(lambda x: x * x * x)(n) for n in xs]\n\n",
        "def keep(xs: list[int], m: int) -> list[int]:\n    ok = lambda x: x % m == 0\n    return [y for y in filter(ok, xs)]\n\n",
        "def twice(xs: list[int]) -> list[int]:\n    dbl = lambda x: x * 2\n    return [y for y in map(dbl, xs)]\n\n",
        "pub def main() uses io:\n    k = 10\n    io.print(f\"{sum(cubes([1, 2]))} {sum(keep([3, 4, 6], 3))} {sum(twice([5]))} {(lambda a, b: a + b + k)(1, 2)}\")\n",
    );
    let (_, d) = lower(src);
    assert!(d.iter().all(|d| d.code.starts_with('N')), "{d:?}");
    let moved = "def f() -> int:\n    k = 1\n    k = 2\n    return (lambda x: x + k)(1)\n";
    assert!(lower(moved).1.iter().any(|d| d.code == "E017"));
    let unknown = "def f() -> int:\n    g = lambda x: x\n    h = g\n    return 1\n";
    assert!(lower(unknown).1.iter().any(|d| d.code == "E017"));
}

#[test]
fn an_operation_a_std_capability_lacks_is_an_unknown_name_with_the_nearest_as_a_fix() {
    // `io.println` is no unsupported feature but a name `io` lacks: E203, with `io.print` as
    // the fix (R298, R651), never E017 (#3204).
    let src =
        "def shout(xs: list[str]) -> None uses io:\n    for s in xs:\n        io.println(s)\n";
    let (_, d) = lower(src);
    let e: Vec<&str> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(e, ["E203"], "{d:?}");
    assert!(d[0].message.contains("println"), "{d:?}");
    assert_eq!(
        apply_fixes(src, &d),
        src.replace("io.println", "io.print"),
        "{d:?}"
    );
}

#[test]
fn a_misspelt_capability_operation_is_reported_once() {
    // #3408: `log`'s level shorthands are fixes for a misspelling, and a call reported as
    // unknown is not also E017 under `?` or `.context`.
    let src = "def main() uses io, log:\n    log.debig(\"hi\")\n";
    let (_, d) = lower(src);
    let e: Vec<&str> = d.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(e, ["E203"], "{d:?}");
    assert_eq!(apply_fixes(src, &d), src.replace("debig", "debug"), "{d:?}");
    for call in ["fs.reed(\"p\")?", "fs.reed(\"p\").context(\"read\")?"] {
        let src = format!(
            "def main() -> None fail Error uses fs, io:\n    s = {call}\n    io.print(s)\n"
        );
        let (_, d) = lower(&src);
        let e: Vec<&str> = d.iter().map(|d| d.code.as_str()).collect();
        assert_eq!(e, ["E203"], "{call}: {d:?}");
    }
}

#[test]
fn only_a_list_method_with_a_receiver_is_offered_for_an_iter() {
    // #3408: `std.list.new` takes no receiver, so `cs.new()` gets the plain E203.
    let src = "def f(s: str) -> int:\n    cs = s.chars()\n    cs.new()\n    return 0\n";
    let (_, d) = lower(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(!d[0].message.contains("collect"), "{d:?}");
    let src = "def f(s: str) -> int:\n    cs = s.chars()\n    cs.sort()\n    return 0\n";
    assert!(lower(src).1[0].message.contains("collect"));
}

#[test]
fn a_narrowed_conditional_keeps_the_optional_type_its_other_arm_needs() {
    let src = "\
def f(p: int | None) -> int | None:
    q = p if p is not None else None
    return q

def g(p: int | None, r: int | None) -> int:
    q = p if p is not None else r
    return q else -1

def h(s: str) -> str:
    i = s.find(\"l\")
    return s[i] if i is not None else \"?\"

pub def main() uses io:
    print(f(3))
    print(f(None))
    print(g(None, 5))
    print(g(None, None))
    print(h(\"hello\"))
    print(h(\"abc\"))
";
    assert_eq!(run_lenient(src), "3\nNone\n5\n-1\nl\n?\n");
    // An other arm whose type follows the expected one, as a generic call's does.
    let src = "\
def absent[T]() -> T | None:
    return None

def f(p: int | None) -> int | None:
    q = p if p is not None else absent()
    return q

pub def main() uses io:
    print(f(3))
    print(f(None))
";
    assert_eq!(run(src), "3\nNone\n");
}

#[test]
fn a_conditional_tried_with_its_narrowed_type_passes_its_failures_once() {
    // The first try at the outer conditional's type is undone: the failure the inner one
    // passes is passed once, by the call that handles it.
    let src = "\
def check(x: int) -> int fail str:
    fail \"bad\"

def f(p: int | None, c: bool, x: int) -> int:
    g: Callable[[int], int] = lambda w: check(w)?
    h = (g.copy() if c else g.copy()) if p is not None else g
    return h(x) else 0

pub def main() uses io:
    print(f(1, True, 2))
";
    assert_eq!(run_lenient(src), "0\n");
}

#[test]
fn a_nested_conditional_is_chosen_again_under_its_parent_probe() {
    // The inner conditional is `int` under the outer narrowing of `p` and `int | None` without
    // it, as the outer one's probe of its first arm lowers it.
    let src = "\
def f(p: int | None, q: int | None) -> int | None:
    r = (q if q is not None else p) if p is not None else None
    return r

pub def main() uses io:
    print(f(1, None))
    print(f(None, 2))
    print(f(1, 2))
";
    assert_eq!(run(src), "1\nNone\n2\n");
}

#[test]
fn nested_narrowing_conditionals_are_lowered_in_linear_time() {
    let n = 15;
    let mut e = "1".to_owned();
    let mut opt = "None".to_owned();
    for i in 0..n {
        e = format!("({e} if p{i} is not None else 1)");
        opt = format!("(p{i} if p{i} is not None else {opt})");
    }
    let params: Vec<_> = (0..n).map(|i| format!("p{i}: int | None")).collect();
    // An unannotated assignment, so each conditional is joined with no expected type.
    let src = format!(
        "def f({p}) -> int:\n    r = {e}\n    return r\n\ndef g({p}) -> int | None:\n    r = {opt}\n    return r\n",
        p = params.join(", ")
    );
    // Deep nesting needs more stack than a test thread has in a debug build.
    let d = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let started = std::time::Instant::now();
            let d = lower(&src).1;
            assert!(started.elapsed().as_secs() < 5, "{:?}", started.elapsed());
            d
        })
        .expect("spawns")
        .join()
        .expect("lowers");
    assert!(!d.iter().any(|d| d.code.starts_with('E')), "{d:?}");
}

#[test]
fn a_match_whose_every_case_returns_keeps_the_loop_entry_narrowing() {
    let src = "\
def f(n0: int | None, go: bool, choice: int) -> int:
    n = n0
    if n is not None:
        while go:
            result = n + 1
            n = None
            match choice:
                case 0:
                    return result
                case _:
                    return result + 1
    return 0

pub def main() uses io:
    print(f(4, True, 0))
    print(f(4, True, 1))
";
    assert_eq!(run(src), "5\n6\n");
}

#[test]
fn a_case_guard_lending_its_own_binding_leaves_the_outer_narrowing() {
    let src = "\
def bump(var k: int) -> bool:
    k += 1
    return True

def f(n: int | None, x: int | None, go: bool) -> int:
    if n is not None:
        while go:
            match x:
                case Some(n) if bump(&n):
                    pass
                case _:
                    pass
            go = False
        return n
    return 0

pub def main() uses io:
    print(f(4, None, False))
    print(f(4, 7, True))
";
    let e: Vec<_> = lower(src)
        .1
        .iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code.clone(), d.span.line))
        .collect();
    // The guard's `&n` lends the case's own binder, which R214 makes mutable (#4514).
    assert!(e.is_empty(), "{e:?}");
}

fn yn_errors(src: &str) -> Vec<String> {
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let (_, d) = elaborate("t.yn", src, &h, Options::default()).expect("supported");
    d.into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code)
        .collect()
}

fn e_codes(src: &str) -> Vec<String> {
    lower(src)
        .1
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code)
        .collect()
}

#[test]
fn an_inner_loops_backedge_carries_no_write_to_the_outer_loop() {
    let src = "\
def f(p0: int | None, go: bool) -> int:
    p = p0
    if p is not None:
        while go:
            _ = p + 1
            while True:
                p = None
                continue
    return 0
";
    assert!(e_codes(src).is_empty(), "{:?}", e_codes(src));
    // The inner loop can leave after the write, so the next outer iteration sees it.
    let src = "\
def f(p0: int | None, go: bool) -> int:
    p = p0
    if p is not None:
        while go:
            _ = p + 1
            while True:
                p = None
                break
    return 0
";
    assert_eq!(e_codes(src), ["E201"]);
}

#[test]
fn a_labelled_break_leaving_the_loop_carries_no_write() {
    let leave = "\
f(o: int?, c: bool) -> int =
  var p = o
  if p is not None
    outer: while c
      let q = p + 1
      while c
        p = None
        break outer
  return 0
";
    assert!(yn_errors(leave).is_empty(), "{:?}", yn_errors(leave));
    let again = leave.replace("break outer", "continue outer");
    assert_eq!(yn_errors(&again), ["E201"]);
}

#[test]
fn a_par_block_that_always_breaks_carries_no_write() {
    let src = "\
def f(o: int | None, c: bool) -> int:
    p = o
    if p is not None:
        while c:
            _ = p + 1
            p = None
            par:
                break
    return 0
";
    assert!(e_codes(src).is_empty(), "{:?}", e_codes(src));
}

#[test]
fn a_nested_conditional_reading_a_narrowed_name_is_lowered_in_linear_time() {
    // Each level narrows its own name; the innermost arm reads `p0`, so a key on every
    // narrowing around it would split per level.
    let n = 15;
    let mut e = "p0 if p0 is not None else \"bad\"".to_owned();
    for i in 1..=n {
        e = format!("({e}) if p{i} is not None else 0");
    }
    let params: Vec<_> = (0..=n).map(|i| format!("p{i}: int | None")).collect();
    let src = format!(
        "def f({}) -> int:\n    x = {e}\n    return 0\n",
        params.join(", ")
    );
    let d = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let started = std::time::Instant::now();
            let d = lower(&src).1;
            assert!(started.elapsed().as_secs() < 5, "{:?}", started.elapsed());
            d
        })
        .expect("spawns")
        .join()
        .expect("lowers");
    assert!(d.iter().any(|d| d.code == "E201"), "{d:?}");
}

#[test]
fn an_erroneous_nested_conditional_is_lowered_in_linear_time() {
    let n = 15;
    let mut e = "\"x\"".to_owned();
    for i in 0..n {
        e = format!("({e} if p{i} is not None else 1)");
    }
    let params: Vec<_> = (0..n).map(|i| format!("p{i}: int | None")).collect();
    let src = format!(
        "def f({}) -> int:\n    r = {e}\n    return 0\n",
        params.join(", ")
    );
    let d = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let started = std::time::Instant::now();
            let d = lower(&src).1;
            assert!(started.elapsed().as_secs() < 5, "{:?}", started.elapsed());
            d
        })
        .expect("spawns")
        .join()
        .expect("lowers");
    assert!(d.iter().any(|d| d.code.starts_with('E')), "{d:?}");
}

#[test]
fn a_rejected_view_bound_is_classed_in_the_slice_context() {
    // A conditional bound takes `int | None` from the slice, so N50 as for a plain one.
    for b in ["(None if c else 1)", "(None if c else None)"] {
        let src = format!("def f(v: StrView, c: bool) -> StrView:\n    return v[:{b}:1]\n");
        let d = lower(&src).1;
        let codes: Vec<_> = d.iter().map(|d| d.code.as_str()).collect();
        assert_eq!(codes, ["E201", "N50"], "{b}: {d:?}");
    }
    // An `int32` bound is no slice end, so no N50.
    let src = "\
def f(v: StrView, k: int32) -> StrView:
    return v[:k:1]
";
    let d = lower(src).1;
    assert!(d.iter().any(|d| d.code == "E201"), "{d:?}");
    assert!(!d.iter().any(|d| d.code == "N50"), "{d:?}");
}

#[test]
fn two_indexes_in_arithmetic_get_the_index_note() {
    let src = "\
def f(s: str) -> int:
    i = s.find(\":\")
    if i is not None:
        return i + i
    return 0
";
    let d = lower(src).1;
    let note = yan_diag::message("E201.str_index_int", &[]);
    assert!(
        d.iter()
            .any(|d| d.code == "E201" && d.notes.contains(&note)),
        "{d:?}"
    );
}

/// A keyword argument a `var` std method stores is tracked as a positional one is: `xs` borrows
/// `source` after `xs.append(x=v)` (#3582).
#[test]
fn a_keyword_argument_a_method_stores_borrows_its_source() {
    let src = "\
pub def main() uses io:
    source = [1, 2]
    v: View[int] = source
    xs: list[View[int]] = []
    xs.append(KW)
    source.append(3)
    for w in xs:
        io.print(f\"{len(w)}\")
";
    assert_eq!(codes(&src.replace("KW", "v")), ["E402"]);
    assert_eq!(codes(&src.replace("KW", "x=v")), ["E402"]);
}

/// #4125: an omitted std default that is a variant of another std module's sum stays omitted
/// beside a module's own sum of that variant's name: `log_stderr()` of `std.test` defaults to
/// `log.InfoLevel()`, which raise builds through `std.log`, not `std.test`.
#[test]
fn raise_omits_a_default_variant_of_another_std_modules_sum() {
    let src = "\
type Level = InfoLevel() | Loud()

pub def main() uses io:
    with log = log_stderr():
        io.print(f\"{Loud() == Loud()}\")
";
    let round = "\
type Round = NearestEven() | Up()

pub def main() uses io:
    io.print(f\"{math.floor_div(7.0, 2.0)} {Up() == Up()}\")
";
    for src in [src, round] {
        let (text, unused) = raised_marked(src);
        assert_eq!(text, src);
        assert!(unused.is_empty(), "{unused:?}");
    }
}

/// Beside a module's own `class Unit` or `class CStr`, Yan Core spells the built-in by its full
/// path, `std.prelude.Unit` and `std.ffi.CStr`, the checker takes the program, and the view back
/// writes the module's own `Unit` return type, the built-in as `None`, and a C string literal
/// with its prefix (RFC 0234 D2, D3, #4447, #4450).
#[test]
fn the_built_in_unit_beside_a_module_s_own_unit_is_its_full_path_and_raises_back() {
    let src = "class Unit:\n    n: int\n\ndef f() -> Unit:\n    return Unit(n=1)\n\n\
               def main() -> None uses io:\n    x = f()\n    print(x.n)\n";
    let (m, _) = lower(src);
    let text = yan_core::print(&m);
    assert!(text.contains("fn f() -> Unit {"), "{text}");
    assert!(
        text.contains("fn main(cap io: Io) -> std.prelude.Unit {"),
        "{text}"
    );
    assert_eq!(run(src), "1\n");
    assert_eq!(
        raised(src),
        "class Unit:\n    n: int\n\ndef f() -> Unit:\n    return Unit(n=1)\n\n\
         def main() uses io:\n    x = f()\n    io.print(f\"{x.n}\")\n"
    );
}

#[test]
fn a_c_string_literal_raises_back_with_its_prefix_beside_a_module_s_own_cstr_or_not() {
    let plain = "def main() uses io:\n    s = c\"abc\"\n    _ = s\n    io.print(\"ok\")\n";
    assert_eq!(raised(plain), plain);
    let own = format!("class CStr:\n    n: int\n\n{plain}");
    let text = yan_core::print(&lower(&own).0);
    assert!(text.contains("let s: std.ffi.CStr = \"abc\""), "{text}");
    assert_eq!(run(&own), "ok\n");
    assert_eq!(raised(&own), own);
}
