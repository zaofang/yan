//! `std.meta` (RFC 0051 stage 1): `Type` handles and `info` at stage 0.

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
            .map(|d| format!("{} {}:{} {}", d.code, d.span.line, d.span.col, d.message))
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

const TYPES: &str = "type Point = { x: int, y: float }\n\
                     type Shape = Circle(r: float) | Rect(w: float, h: float) | Dot()\n\
                     type P = Point\n\n";

#[test]
fn info_describes_records_sums_newtypes_and_builtins() {
    let src = format!(
        "{TYPES}\
         describe(t: Type) -> str =\n\
         \x20 match meta.info(t)\n\
         \x20   Record(info:) -> \"record \\(info.name) \\(info.fields.len()) \\(info.fields[1].name)\"\n\
         \x20   Sum(info:) -> \"sum \\(info.name) \\(info.variants.len()) \\(info.variants[1].fields.len())\"\n\
         \x20   Newtype(info:) -> \"newtype \\(info.name)\"\n\
         \x20   Scalar(info:) -> \"scalar \\(info.name) \\(info.bits) \\(info.signed) \\(info.float)\"\n\
         \x20   Optional(inner:) -> \"optional\"\n\
         \x20   Builtin(info:) -> \"builtin \\(info.name) \\(info.args.len())\"\n\
         \x20   _ -> \"other\"\n\n\
         let a: str = #describe(Point)\n\
         let b: str = #describe(Shape)\n\
         let d: str = #describe(i32)\n\
         let e: str = #describe(List[int])\n\n\
         main() uses io =\n\
         \x20 io.print(a)\n\
         \x20 io.print(b)\n\
         \x20 io.print(d)\n\
         \x20 io.print(e)\n"
    );
    assert_eq!(
        run(&src),
        "record Point 2 y\nsum Shape 3 2\nscalar i32 32 True False\nbuiltin List 1\n"
    );
}

#[test]
fn handles_compare_by_identity_through_aliases() {
    let src = format!(
        "{TYPES}\
         same(a: Type, b: Type) -> bool = a == b\n\n\
         field_is(t: Type, u: Type) -> bool =\n\
         \x20 match meta.info(t)\n\
         \x20   Record(info:) -> info.fields[0].ty == u\n\
         \x20   _ -> False\n\n\
         let a: bool = #same(P, Point)\n\
         let b: bool = #same(Point, Shape)\n\
         let c: bool = #field_is(Point, int)\n\n\
         main() uses io =\n\
         \x20 io.print(\"\\(a) \\(b) \\(c)\")\n"
    );
    assert_eq!(run(&src), "True False True\n");
}

#[test]
fn type_info_needs_a_wildcard_arm() {
    let src = format!(
        "{TYPES}\
         n(t: Type) -> int =\n\
         \x20 match meta.info(t)\n\
         \x20   Record(info:) -> 1\n\n\
         main() uses io =\n\
         \x20 io.print(\"\")\n"
    );
    assert!(matches!(&yn(&src).1[..], [e] if e.starts_with("E503")));
}

#[test]
fn a_type_stays_at_stage_0() {
    let src = format!(
        "{TYPES}\
         ident(t: Type) -> Type = t\n\n\
         let t: Type = #ident(Point)\n\n\
         main() uses io =\n\
         \x20 io.print(\"\\(ident(Point))\")\n"
    );
    let d = yn(&src).1;
    assert!(
        d.len() == 2 && d.iter().all(|e| e.starts_with("E262")),
        "{d:?}"
    );
}

const MIRROR: &str = "type Point = { x: int, y: float }\n\n\
                      mirror(t: Type) -> Type =\n\
                      \x20 match meta.info(t)\n\
                      \x20   Record(info:) ->\n\
                      \x20     let fields = info.fields.map(f -> FieldInfo(name: f.name + \"2\", ty: f.ty, vis: Pub(), annotations: []))\n\
                      \x20     meta.record_type(RecordInfo(name: \"Mirror\", params: [], fields: fields, annotations: [], layout: None))\n\
                      \x20   _ -> t\n\n";

#[test]
fn a_type_function_reifies_a_record() {
    let src = format!(
        "{MIRROR}\
         type Twin = mirror(Point)\n\
         type Again = mirror(Point)\n\n\
         main() uses io =\n\
         \x20 let a: Twin = Mirror(x2: 1, y2: 2.5)\n\
         \x20 let b: Again = Mirror(x2: 3, y2: 2.5)\n\
         \x20 io.print(\"\\(a.x2) \\(b.y2)\")\n"
    );
    assert_eq!(run(&src), "1 2.5\n");
}

#[test]
fn a_reified_name_that_is_taken_is_e265() {
    let src = format!(
        "{MIRROR}\
         type Mirror = Point\n\
         type Twin = mirror(Point)\n\n\
         main() uses io =\n\
         \x20 io.print(\"\")\n"
    );
    assert!(
        yn(&src).1.iter().any(|d| d.starts_with("E265")),
        "{:?}",
        yn(&src).1
    );
}

#[test]
fn type_functions_reify_sums_and_newtypes_and_chain() {
    let src = "type Shape = Circle(r: float) | Dot()\n\n\
               wrap(t: Type, n: int) -> Type =\n\
               \x20 match meta.info(t)\n\
               \x20   Sum(info:) ->\n\
               \x20     let vs = info.variants.map(v -> VariantInfo(name: v.name + \"\\(n)\", fields: v.fields))\n\
               \x20     meta.sum_type(SumInfo(name: \"S\\(n)\", params: [], variants: vs, annotations: [], layout: None))\n\
               \x20   _ -> meta.newtype(NewtypeInfo(name: \"N\\(n)\", inner: t, annotations: []))\n\n\
               type Wrapped = wrap(Shape, 1)\n\
               type Id = wrap(int, 2)\n\
               type Both = wrap(Wrapped, 3)\n\n\
               main() uses io =\n\
               \x20 let w: Wrapped = Circle1(r: 2.0)\n\
               \x20 let i: Id = N2(7)\n\
               \x20 let b: Both = Circle13(r: 1.0)\n\
               \x20 io.print(\"\\(w) \\(i.value) \\(b)\")\n";
    let out = run(src);
    assert!(
        out.contains("Circle1") && out.contains('7') && out.contains("Circle13"),
        "{out}"
    );
}

#[test]
fn yan_agent_applies_type_functions_but_does_not_define_one() {
    let src = "class Point:\n    x: int\n\ndef same(t: Type) -> Type:\n    return t\n\ndef main() -> None:\n    pass\n";
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(
        d.iter().all(|d| d.severity != yan_diag::Severity::Error),
        "{d:?}"
    );
    let (_, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
    assert!(d.iter().any(|d| d.code == "E283"), "{d:?}");
}

#[test]
fn a_type_function_called_at_run_time_is_e262() {
    let src = format!(
        "{MIRROR}\
         main() uses io =\n\
         \x20 let t = mirror(Point)\n\
         \x20 io.print(\"\")\n"
    );
    assert!(
        yn(&src).1.iter().any(|d| d.starts_with("E262")),
        "{:?}",
        yn(&src).1
    );
}

#[test]
fn an_application_may_appear_in_any_type_position() {
    let src = format!(
        "{MIRROR}\
         type Box = {{ inner: mirror(Point), more: List[mirror(Point)] }}\n\n\
         twin(p: mirror(Point)) -> mirror(Point) =\n\
         \x20 p\n\n\
         main() uses io =\n\
         \x20 let a: mirror(Point) = Mirror(x2: 1, y2: 2.5)\n\
         \x20 let b = Box(inner: twin(a), more: [a])\n\
         \x20 io.print(\"\\(b.inner.x2) \\(b.more.len())\")\n"
    );
    assert_eq!(run(&src), "1 1\n");
}

#[test]
fn application_arguments_are_stage_0_constants_and_calls() {
    let src = "type Shape = Circle(r: float) | Dot()\n\n\
               let k: int = 3\n\n\
               two() -> int = 2\n\n\
               wrap(t: Type, n: int) -> Type =\n\
               \x20 meta.newtype(NewtypeInfo(name: \"N\\(n)\", inner: t, annotations: []))\n\n\
               main() uses io =\n\
               \x20 let a: wrap(int, k) = N3(7)\n\
               \x20 let b: wrap(int, two() + 1) = N3(8)\n\
               \x20 io.print(\"\\(a.value) \\(b.value)\")\n";
    assert_eq!(run(src), "7 8\n");
}

#[test]
fn an_application_that_depends_on_its_own_result_is_not_a_hang() {
    let src = format!(
        "{MIRROR}\
         type Loop = mirror(Loop)\n\n\
         main() uses io =\n\
         \x20 io.print(\"\")\n"
    );
    assert!(
        yn(&src).1.iter().any(|d| d.starts_with("E261")),
        "{:?}",
        yn(&src).1
    );
}

#[test]
fn applications_run_in_dependency_order() {
    let src = "wrap(t: Type, n: int) -> Type =\n\
               \x20 meta.newtype(NewtypeInfo(name: \"N\\(n)\", inner: t, annotations: []))\n\n\
               type Outer = wrap(Inner, 2)\n\
               type Inner = wrap(int, 1)\n\n\
               main() uses io =\n\
               \x20 let o: Outer = N2(N1(5))\n\
               \x20 io.print(\"\\(o.value.value)\")\n";
    assert_eq!(run(src), "5\n");
}

#[test]
fn info_reports_a_newtype_as_a_newtype() {
    let src = "type Meters = newtype[float]\n\n\
               kind(t: Type) -> str =\n\
               \x20 match meta.info(t)\n\
               \x20   Newtype(info:) -> \"newtype \\(info.name)\"\n\
               \x20   Record(info:) -> \"record\"\n\
               \x20   _ -> \"other\"\n\n\
               let k: str = #kind(Meters)\n\n\
               main() uses io =\n\
               \x20 io.print(k)\n";
    assert_eq!(run(src), "newtype Meters\n");
}

const GUARDED: &str = "type Point = { x: int, y: float }\n\n\
                       pick(t: Type, n: int) -> Type =\n\
                       \x20 if n > 1\n\
                       \x20   #compile_error(\"n must be 1\")\n\
                       \x20 t\n\n";

#[test]
fn compile_error_in_a_type_function_is_e270_at_the_application() {
    let src = format!(
        "{GUARDED}\
         type Bad = pick(Point, 2)\n\n\
         main() uses io =\n\
         \x20 io.print(\"\")\n"
    );
    let d = yn(&src).1;
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(
        d[0].starts_with("E270 8:1") && d[0].contains("n must be 1"),
        "{d:?}"
    );
}

#[test]
fn compile_error_not_reached_is_no_error() {
    let src = format!(
        "{GUARDED}\
         type Fine = pick(Point, 1)\n\n\
         main() uses io =\n\
         \x20 let p: Fine = Point(x: 1, y: 2.5)\n\
         \x20 io.print(\"\\(p.x)\")\n"
    );
    assert_eq!(run(&src), "1\n");
}

#[test]
fn a_type_function_may_not_use_capabilities_or_unsafe() {
    let io = "type Point = { x: int, y: float }\n\n\
              noisy(t: Type) -> Type uses io =\n\
              \x20 io.print(\"hi\")\n\
              \x20 t\n\n\
              type Bad = noisy(Point)\n\n\
              main() uses io =\n\
              \x20 io.print(\"\")\n";
    let d = yn(io).1;
    assert!(
        d.iter().any(|e| e.starts_with("E268") && e.contains("io")),
        "{d:?}"
    );
    let helper = "type Point = { x: int, y: float }\n\n\
                  raw() -> int =\n\
                  \x20 unsafe  -- safety: the arguments are live for the call (6.8: targets live)\n\
                  \x20   1\n\n\
                  viaraw(t: Type) -> Type =\n\
                  \x20 let n = raw()\n\
                  \x20 t\n\n\
                  type Bad = viaraw(Point)\n\n\
                  main() uses io =\n\
                  \x20 io.print(\"\")\n";
    let d = yn(helper).1;
    assert!(
        d.iter()
            .any(|e| e.starts_with("E268") && e.contains("unsafe")),
        "{d:?}"
    );
}

#[test]
fn info_reports_field_annotations_and_reifiers_keep_them() {
    let src = "type Point = { @tag x: int, y: float }\n\n\
               tags(t: Type) -> str =\n\
               \x20 match meta.info(t)\n\
               \x20   Record(info:) -> \"\\(info.fields[0].annotations.len()) \\(info.fields[0].annotations[0].name) \\(info.fields[1].annotations.len())\"\n\
               \x20   _ -> \"other\"\n\n\
               clone_of(t: Type) -> Type =\n\
               \x20 match meta.info(t)\n\
               \x20   Record(info:) -> meta.record_type(RecordInfo(name: \"Copy\", params: [], fields: info.fields, annotations: [], layout: None))\n\
               \x20   _ -> t\n\n\
               type Twin = clone_of(Point)\n\n\
               let a: str = #tags(Point)\n\
               let b: str = #tags(Twin)\n\n\
               main() uses io =\n\
               \x20 io.print(a)\n\
               \x20 io.print(b)\n";
    assert_eq!(run(src), "1 tag 0\n1 tag 0\n");
}

#[test]
fn info_describes_array_axes() {
    let src = "type Grid = Array[3, str, f64]\n\n\
               axis(t: Type, i: int) -> str =\n\
               \x20 match meta.info(t)\n\
               \x20   Array(info:) ->\n\
               \x20     match info.axes[i]\n\
               \x20       Positional(size:) -> \"\\(size)\"\n\
               \x20       Variable(name:) -> name.copy()\n\
               \x20       Labelled(label:) -> \"label \\(label == str)\"\n\
               \x20   _ -> \"other\"\n\n\
               shape(t: Type) -> str =\n\
               \x20 match meta.info(t)\n\
               \x20   Array(info:) -> \"\\(info.axes.len()) \\(axis(t, 0)) \\(axis(t, 1)) \\(info.elem == f64)\"\n\
               \x20   _ -> \"other\"\n\n\
               let s: str = #shape(Grid)\n\n\
               main() uses io =\n\
               \x20 io.print(s)\n";
    assert_eq!(run(src), "2 3 label True True\n");
}

#[test]
fn info_describes_a_trait() {
    let src = "trait Acquirer\n\
               \x20 send(self, pan: str, minor: int) -> bool\n\n\
               methods(t: Type) -> str =\n\
               \x20 match meta.info(t)\n\
               \x20   Trait(info:) -> \"\\(info.name) \\(info.methods.len()) \\(info.methods[0].name) \\(info.methods[0].sig.params.len())\"\n\
               \x20   _ -> \"other\"\n\n\
               let m: str = #methods(Acquirer)\n\n\
               main() uses io =\n\
               \x20 io.print(m)\n";
    assert_eq!(run(src), "Acquirer 1 send 3\n");
}

#[test]
fn an_application_inside_a_larger_expression_is_hoisted() {
    let src = "same(t: Type) -> Type =\n\
               \x20 t\n\n\
               main() uses io =\n\
               \x20 io.print(\"\\(f(1 as same(i64)))\")\n";
    let (ast, _) = yan_yn::parse("t.yn", src);
    let (mut h, _) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    crate::tyapp::hoist(&mut h, &mut Default::default());
    let aliases: Vec<_> = h
        .items
        .iter()
        .filter_map(|it| match &it.kind {
            j::ItemKind::Type(d) => Some(d.name.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(aliases, ["__app_1"]);
}

#[test]
fn info_reports_no_layout_for_default_layout() {
    let src = format!(
        "{TYPES}\
         show(l: Layout?) -> str =\n\
         \x20 match l\n\
         \x20   Some(x) -> \"\\(x.size) \\(x.align)\"\n\
         \x20   None -> \"none\"\n\n\
         lay(t: Type) -> str =\n\
         \x20 match meta.info(t)\n\
         \x20   Record(info:) -> show(info.layout)\n\
         \x20   Sum(info:) -> show(info.layout)\n\
         \x20   _ -> \"other\"\n\n\
         let a: str = #lay(Point)\n\
         let b: str = #lay(Shape)\n\
\n\
         main() uses io =\n\
         \x20 io.print(a)\n\
         \x20 io.print(b)\n"
    );
    assert_eq!(run(&src), "none\nnone\n");
}

#[test]
fn info_reports_the_layout_of_a_bits_record() {
    let src = "@layout(bits(u16))\n\
               type Reg = { lo: u8, hi: u8 }\n\n\
               show(l: Layout?) -> str =\n\
               \x20 match l\n\
               \x20   Some(x) -> \"\\(x.size) \\(x.align)\"\n\
               \x20   None -> \"none\"\n\n\
               lay(t: Type) -> str =\n\
               \x20 match meta.info(t)\n\
               \x20   Record(info:) -> show(info.layout)\n\
               \x20   _ -> \"other\"\n\n\
               let a: str = #lay(Reg)\n\n\
               main() uses io =\n\
               \x20 io.print(a)\n";
    assert_eq!(run(src), "2 2\n");
}

/// #2023 item 8: a function with a callable parameter or `/` is a subject.
#[test]
fn attribute_function_reads_a_callable_parameter() {
    let src = "\
         @attribute\n\
         describe(d: DeclInfo, key: str) -> List[Decl] =\n\
         \x20 match d.subject\n\
         \x20   Fn(sig:) -> [meta.const_item(key, \"\\(d.name) \\(sig.params.len()) \\(shape(sig.params[0]))\")]\n\
         \x20   _ -> []\n\
         \n\
         shape(t: Type) -> str =\n\
         \x20 match meta.info(t)\n\
         \x20   Fn(info:) -> \"fn \\(info.params.len()) \\(info.ret == int)\"\n\
         \x20   Scalar(info:) -> info.name\n\
         \x20   _ -> \"other\"\n\
         \n\
         @describe(key: \"apply_decl\")\n\
         apply(f: (int, int) -> int, a: int, b: int) -> int = f(a, b)\n\
         \n\
         @describe(key: \"clamp_decl\")\n\
         clamp(x: int, /, lo: int, hi: int) -> int = if x < lo then lo else if x > hi then hi else x\n\
         \n\
         add(a: int, b: int) -> int = a + b\n\
         \n\
         main() uses io =\n\
         \x20 io.print(apply_decl)\n\
         \x20 io.print(clamp_decl)\n\
         \x20 io.print(\"\\(apply(add, 1, 2)) \\(clamp(9, lo: 0, hi: 5))\")\n\
";
    assert_eq!(run(src), "apply 3 fn 2 True\nclamp 3 i64\n3 5\n");
}

/// #2023 item 19: a bound on a parameter of a generic record or sum reaches `ParamInfo.bounds`,
/// and the instances run.
#[test]
fn bounds_on_a_generic_type_reach_param_info() {
    let src = r#"@attribute
shaped(d: DeclInfo) -> List[Decl] =
  match d.subject
    Type(ty:) -> [meta.const_item("shape_" + d.name.lower(), shape(ty))]
    _ -> []

shape(t: Type) -> str =
  match meta.info(t)
    Record(info:) -> "\(describe(info.params[0])) \(describe(info.params[1]))"
    Sum(info:) -> describe(info.params[0])
    _ -> "other"

describe(p: Type) -> str =
  match meta.info(p)
    Param(info:) -> "param \(info.name) \(info.bounds.len()) \(names(info.bounds))"
    _ -> "other"

names(ts: List[Type]) -> str = name(ts[0])

name(t: Type) -> str =
  match meta.info(t)
    Trait(info:) -> info.name
    _ -> "?"

trait Named
  name(self) -> str

type P = { v: int }

impl Named for P
  name(self) -> str = "p"

@shaped
type Pair[T: Eq + Ord, U: Named] = { a: T, b: U }

@shaped
type Tree[T: Eq] = Leaf() | Node(v: T)

first[T: Eq + Ord, U: Named](p: Pair[T, U]) -> T = p.a

main() uses io =
  io.print(shape_pair)
  io.print(shape_tree)
  let p = Pair(a: 3, b: P(v: 1))
  io.print(first(p))
  let t: Tree[int] = Node(v: 2)
  match t
    Node(v:) -> io.print(v)
    Leaf() -> io.print("leaf")
"#;
    assert_eq!(
        run(src),
        "param T 2 Eq param U 1 Named
param T 1 Eq
3
2
"
    );
}

/// 10.1: every written or constructed instance satisfies the bounds of its type, E221 otherwise;
/// a type parameter given as an argument must carry the bound itself.
#[test]
fn an_instance_that_breaks_a_bound_is_e221() {
    let src = r#"trait Named
  name(self) -> str

type P = { v: int }

impl Named for P
  name(self) -> str = "p"

type Box[T: Named] = { v: T }

type Opt[T: Named] = No() | Yes(v: T)

type Holder = { b: Box[int] }

type Wrap[T] = { b: Box[T] }

type Good[T: Named] = { b: Box[T], o: Opt[T] }

open[T](b: Box[T]) -> T = b.v

fine[T: Named](b: Box[T]) -> T = b.v

main() uses io =
  let a = Box(v: 1)
  let b: Opt[str] = No()
  let c = Yes(v: 2.5)
  let ok = Box(v: P(v: 1))
  io.print(fine(ok).v)
"#;
    let (_, d) = yn(src);
    let e: Vec<_> = d.iter().filter(|d| d.starts_with("E")).collect();
    let at: Vec<_> = e
        .iter()
        .map(|d| d.split(' ').take(2).collect::<Vec<_>>().join(" "))
        .collect();
    assert_eq!(
        at,
        [
            "E221 13:20",
            "E221 15:21",
            "E221 19:9",
            "E221 24:11",
            "E221 25:3",
            "E221 26:11"
        ],
        "{d:?}"
    );
    assert!(
        e[1].contains("`T` does not implement `Named`, which `Box` requires"),
        "{d:?}"
    );
}

/// R1004: `x as dyn Trait` boxes `x` by an explicit coercion, moved at its last use and copied
/// from a literal; the source must implement the trait (E221) and the trait must exist (E200).
#[test]
fn as_dyn_coerces_by_last_use() {
    let src = r#"trait Area
  area(self) -> int

type Sq = { s: int }

impl Area for Sq
  area(self) -> int = self.s * self.s

impl Area for int
  area(self) -> int = self

total[T: Area](x: T) -> int = x.area()

main() uses io =
  let q = Sq(s: 3)
  let d: dyn Area = q as dyn Area
  let n = 2 as dyn Area
  io.print(total(d) + n.area())
"#;
    let (m, d) = yn(src);
    assert!(d.iter().all(|d| !d.starts_with('E')), "{d:?}");
    let core = yan_core::print(&m);
    assert!(core.contains("dyn move q"), "{core}");
    assert!(core.contains("dyn copy _t1"), "{core}");
    assert!(core.contains(": dyn Area"), "{core}");

    let bad = r#"trait Area
  area(self) -> int

type Sq = { s: int }

main() uses io =
  let a = Sq(s: 1) as dyn Area
  let b = 2 as dyn Nope
  io.print(1)
"#;
    let (_, d) = yn(bad);
    let at: Vec<_> = d
        .iter()
        .filter(|d| d.starts_with('E'))
        .map(|d| d.split(' ').take(2).collect::<Vec<_>>().join(" "))
        .collect();
    assert_eq!(at, ["E221 7:11", "E200 8:11"], "{d:?}");
}

/// The words of a string literal name no item: the module name in a `DeclInfo` is `main` here, and a
/// run that reached `main` would be refused for its `io` (E268, #4817).
#[test]
fn a_word_in_a_literal_reaches_no_item() {
    let src = "@attribute\n\
        describe(d: DeclInfo, key: str) -> List[Decl] = [meta.const_item(key, shape(d))]\n\n\
        shape(d: DeclInfo) -> str = \"\\(d.name) of the main module\"\n\n\
        @describe(key: \"five_decl\")\n\
        five() -> int = 5\n\n\
        main() uses io = io.print(five_decl)\n";
    let (ast, _) = yan_yn::parse("main.yn", src);
    let (h, _) = yan_yn::lower("main.yn", src, &ast).expect("lowers");
    let opts = Options {
        yn: true,
        ..Options::default()
    };
    let (m, d) = elaborate("main.yn", src, &h, opts).expect("supported");
    assert!(d.iter().all(|d| !d.code.starts_with('E')), "{d:?}");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(out, b"five of the main module\n");
}
