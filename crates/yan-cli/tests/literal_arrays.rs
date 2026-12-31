//! A literal-sized array keeps its sizes in Yan Core (11.2, RFC 0206, #3593). `Array[3, int]` was
//! spelled `List[i64]`, its storage, so every identity read from Yan Core text took `Array[3, int]`,
//! `Array[4, int]` and `list[int]` for one type: a group opened at each with no `contract` panic,
//! directly, through actor handles and through a generic function; two impls of a trait for arrays
//! of different sizes dispatched to one, also through a generic instance; `meta.info` of an array
//! was the list's; and functions over each hashed the same. Yan Core now spells the sizes, the
//! storage stays the row-major list on every engine, and the outputs below are the interpreter's.
//! Native code still refuses a group of non-handles and a trait call on a built-in collection
//! (E017), and keeps refusing them.

mod common;

use std::process::Command;

const ENGINES: [&[&str]; 4] = [
    &["--backend", "interp"],
    &["--backend", "machine"],
    &["--backend", "cranelift"],
    &["--ub"],
];

/// Exit code, stdout and stderr of `yan run FLAGS m.EXT` with `src` as the file.
fn run(name: &str, ext: &str, flags: &[&str], src: &str) -> (Option<i32>, String, String) {
    let tag: String = flags
        .concat()
        .chars()
        .filter(char::is_ascii_alphanumeric)
        .collect();
    let dir = common::TempDir::new(&format!("yan-literal-arrays-{name}-{tag}"));
    let file = dir.join(format!("m.{ext}"));
    std::fs::write(&file, src).unwrap();
    let out = Command::new(common::yan())
        .arg("run")
        .args(flags)
        .arg(&file)
        .output()
        .unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (out.status.code(), text(out.stdout), text(out.stderr))
}

/// Every engine exits with `code`, prints `want` and, for a panic, says `panic` on stderr.
fn agree(name: &str, ext: &str, src: &str, code: i32, want: &str, panic: Option<&str>) {
    for flags in ENGINES {
        let (got, out, err) = run(name, ext, flags, src);
        assert_eq!(got, Some(code), "{name} {flags:?}: {err}");
        assert_eq!(out, want, "{name} {flags:?}: {err}");
        if let Some(p) = panic {
            assert!(err.starts_with(p), "{name} {flags:?}: {err}");
        }
    }
}

/// The interpreter exits with `code` and prints `want`; native code refuses the program with an
/// E017 that names `refused`.
fn interp_only(name: &str, ext: &str, src: &str, code: i32, want: &str, refused: &str) {
    let (got, out, err) = run(name, ext, ENGINES[0], src);
    assert_eq!(got, Some(code), "{name}: {err}");
    assert_eq!(out, want, "{name}: {err}");
    for flags in &ENGINES[1..] {
        let (got, out, err) = run(name, ext, flags, src);
        assert_eq!(got, Some(1), "{name} {flags:?}: {out}{err}");
        assert!(
            err.starts_with("E017 ") && err.contains(refused),
            "{name} {flags:?}: {err}"
        );
    }
}

const GROUP_HANDLES: &str = r#"class Cell[T]:
    v: T

def count[A](name: str, like: list[A]) -> int uses cluster:
    g: Group[Remote[Actor[Cell[A]]]] = cluster.group(name)
    return len(g.members()) + len(like)

@remote
def make(start: int) -> Cell[Array[3, int]]:
    return Cell(v=[start, start, start])

pub def main() -> None uses io, cluster:
    with cluster = sim(2, 3):
        a = cluster.spawn(ChildSpec(make, (1,), restart=temporary), placement=On(cluster.nodes()[1]))
        g: Group[Remote[Actor[Cell[Array[3, int]]]]] = cluster.group("w")
        g.join(a)
        io.print(f"{len(g.members())}")
        same: list[Array[3, int]] = []
        io.print(f"{count('w', same)}")
        other: list[Array[4, int]] = []
        io.print(f"{count('w', other)}")
"#;

const GROUP_LIST: &str = r#"class Cell[T]:
    v: T

@remote
def make(start: int) -> Cell[Array[3, int]]:
    return Cell(v=[start, start, start])

pub def main() -> None uses io, cluster:
    with cluster = sim(2, 3):
        a = cluster.spawn(ChildSpec(make, (1,), restart=temporary), placement=On(cluster.nodes()[1]))
        g: Group[Remote[Actor[Cell[Array[3, int]]]]] = cluster.group("w")
        g.join(a)
        io.print(f"{len(g.members())}")
        h: Group[Remote[Actor[Cell[list[int]]]]] = cluster.group("w")
        io.print(f"{len(h.members())}")
"#;

const GROUP_ELEMENTS: &str = r#"pub def main() -> None uses io, cluster:
    with cluster = sim(1, 3):
        a: Group[Array[3, int]] = cluster.group("w")
        io.print(f"{len(a.members())}")
        b: Group[Array[4, int]] = cluster.group("w")
        io.print(f"{len(b.members())}")
"#;

#[test]
fn a_group_tells_array_sizes_apart_directly_and_through_a_generic_function() {
    agree(
        "group-generic",
        "yag",
        GROUP_HANDLES,
        101,
        "1\n1\n",
        Some(
            "panic(contract): group `w` holds `Remote[Actor[Cell[Array[3, i64]]]]`, so it cannot \
             be opened as a group of `Remote[Actor[Cell[Array[4, i64]]]]`",
        ),
    );
}

#[test]
fn a_group_of_arrays_is_no_group_of_lists() {
    agree(
        "group-list",
        "yag",
        GROUP_LIST,
        101,
        "1\n",
        Some(
            "panic(contract): group `w` holds `Remote[Actor[Cell[Array[3, i64]]]]`, so it cannot \
             be opened as a group of `Remote[Actor[Cell[List[i64]]]]`",
        ),
    );
}

#[test]
fn a_group_of_array_elements_keeps_their_sizes_on_the_interpreter() {
    interp_only(
        "group-elements",
        "yag",
        GROUP_ELEMENTS,
        101,
        "0\n",
        "members that are not handles",
    );
}

const IMPLS: &str = r#"trait Named
  name(self) -> str

impl Named for Array[3, int]
  name(self) -> str = "three"

impl Named for Array[4, int]
  name(self) -> str = "four"

impl Named for List[int]
  name(self) -> str = "list"

describe[T: Named](x: T) -> str = x.name()

main() uses io =
  let a: Array[3, int] = [1, 2, 3]
  let b: Array[4, int] = [1, 2, 3, 4]
  let l: List[int] = [1, 2]
  io.print("\(a.name()) \(b.name()) \(l.name())")
  io.print("\(describe(a)) \(describe(b)) \(describe(l))")
"#;

#[test]
fn impls_for_arrays_of_other_sizes_and_for_the_list_dispatch_apart() {
    interp_only(
        "impls",
        "yn",
        IMPLS,
        0,
        "three four list\nthree four list\n",
        "call of `Named.name` in native code",
    );
}

const INFO: &str = r#"@attribute
shaped(d: DeclInfo) -> List[Decl] =
  match d.subject
    Type(ty:) -> [meta.const_item("shape_" + d.name.lower(), shape(ty))]
    _ -> []

shape(t: Type) -> str =
  match meta.info(t)
    Record(info:) -> "\(describe(info.fields[0].ty)) / \(describe(info.fields[1].ty))"
    _ -> "other"

describe(p: Type) -> str =
  match meta.info(p)
    Array(info:) -> "array \(size(info.axes[0])) \(size(info.axes[1]))"
    Builtin(info:) -> "builtin \(info.name)"
    _ -> "other"

size(a: Axis) -> str =
  match a
    Positional(size:) -> "\(size)"
    _ -> "?"

@shaped
type Grid = { a: Array[2, 3, int], b: List[int] }

main() uses io =
  io.print(shape_grid)
"#;

#[test]
fn meta_info_of_an_array_is_an_array_with_its_sizes() {
    agree("info", "yn", INFO, 0, "array 2 3 / builtin List\n", None);
}

/// Storage stays the row-major list: literals, grids, indices, copies, equality, fields,
/// returns, `var` parameters, generics, a list of arrays and floats, on every engine.
const STORAGE: &str = r#"class Box:
    a: Array[2, 2, int]
    tag: str

def total(xs: Array[3, int]) -> int:
    return xs[0] + xs[1] + xs[2]

def make(n: int) -> Array[3, int]:
    return [n, n * 2, n * 3]

def grid(n: int) -> Array[2, 2, int]:
    return [[n, n + 1], [n + 2, n + 3]]

def bump(var xs: Array[3, int]) -> None:
    xs[0] += 10

def pick[T](c: bool, a: T, b: T) -> T:
    if c:
        return a
    return b

def shown[T](x: T) -> str:
    return f"{x}"

pub def main() -> None uses io:
    a: Array[2, 3, int] = [[1, 2, 3], [4, 5, 6]]
    v = a[(1, 2)]
    io.print(f"{v} {a}")
    b = a.copy()
    io.print(f"{b == a}")
    c = make(2)
    io.print(f"{total(c.copy())} {c}")
    d: Array[3, int] = [1, 1, 1]
    bump(&d)
    d[2] = 7
    io.print(f"{d}")
    bx = Box(a=[[1, 2], [3, 4]], tag="t")
    w = bx.a[(1, 0)]
    io.print(f"{w} {bx} {grid(5)}")
    e = pick(False, c.copy(), d.copy())
    io.print(f"{e} {shown(c.copy())} {shown(a.copy())}")
    xs: list[Array[3, int]] = [c, d]
    io.print(f"{xs} {len(xs)}")
    f: Array[2, float] = [1.5, 2.5]
    io.print(f"{f[0] + f[1]}")
"#;

const STORAGE_OUT: &str = "6 [1, 2, 3, 4, 5, 6]
True
12 [2, 4, 6]
[11, 1, 7]
3 Box(a=[1, 2, 3, 4], tag='t') [5, 6, 7, 8]
[11, 1, 7] [2, 4, 6] [1, 2, 3, 4, 5, 6]
[[2, 4, 6], [11, 1, 7]] 2
4.0
";

#[test]
fn arrays_are_stored_as_their_lists_on_every_engine() {
    agree("storage", "yag", STORAGE, 0, STORAGE_OUT, None);
}

const KERNEL: &str = r#"@kernel(tile: 2, 3)
@access(a: rows(0, halo: 1), out: rows(0))
mix(at: TileOrigin, a: Array[4, 3, float]) -> Array[4, 3, float] =
  for i in range(0, 2)
    for j in range(0, 3)
      out[at.i0 + i, j] = a[at.i0 + i, j] + a[at.i0 + 1 - i, j] * 0.5

main() fail KernelFault uses io, gpu =
  let a: Array[4, 3, float] = [1.0 2.0 3.0; 4.0 5.0 6.0; 7.0 8.0 9.0; 10.0 11.0 12.0]
  let r = gpu.launch(mix, a)?
  io.print("\(r[0, 0]) \(r[1, 2]) \(r[2, 1]) \(r[3, 0])")
"#;

#[test]
fn a_kernel_over_arrays_runs_on_every_engine() {
    agree("kernel", "yn", KERNEL, 0, "3.0 7.5 13.5 13.5\n", None);
}

#[test]
fn an_array_of_other_sizes_or_a_list_is_still_e201() {
    let src = r#"def first(x: Array[3, int]) -> int:
    return x[0]

def total(xs: list[int]) -> int:
    return len(xs)

pub def main() uses io:
    a: Array[4, int] = [1, 2, 3, 4]
    l: list[int] = [1, 2, 3]
    io.print(f"{first(a)} {first(l)} {total(a)}")
"#;
    let (code, out, err) = run("e201", "yag", ENGINES[0], src);
    assert_eq!(code, Some(1), "{out}{err}");
    let codes: Vec<&str> = err.lines().filter_map(|l| l.split(' ').next()).collect();
    assert_eq!(codes, ["E201", "E201", "E201"], "{err}");
    assert!(
        err.contains("expected `Array[3, int]`, found `Array[4, int]`"),
        "{err}"
    );
}

/// `yan hash` of a module of one function over `ty`: its identity hash.
fn identity(name: &str, ty: &str) -> String {
    let dir = common::TempDir::new(&format!("yan-literal-arrays-hash-{name}"));
    let file = dir.join("m.yag");
    std::fs::write(&file, format!("def f(x: {ty}) -> int:\n    return 0\n")).unwrap();
    let out = Command::new(common::yan())
        .arg("hash")
        .arg(&file)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8(out.stdout).unwrap();
    text.split('\t')
        .nth(1)
        .expect("an identity hash")
        .to_owned()
}

#[test]
fn items_over_arrays_of_other_sizes_hash_apart() {
    let three = identity("three", "Array[3, int]");
    let four = identity("four", "Array[4, int]");
    let list = identity("list", "list[int]");
    assert_ne!(three, four);
    assert_ne!(three, list);
    assert_ne!(four, list);
    assert_eq!(three, identity("three-again", "Array[3, int]"));
}

#[test]
fn a_property_test_draws_an_array_of_its_size() {
    let dir = common::TempDir::new("yan-literal-arrays-prop");
    std::fs::write(
        dir.join("m.yag"),
        "def test_sizes(a: Array[3, int], g: Array[2, 2, int]):\n    \
         assert a[2] == a[2] and g[(1, 1)] == g[(1, 1)]\n",
    )
    .unwrap();
    let out = Command::new(common::yan())
        .args(["test", "--no-cache"])
        .current_dir(&*dir)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{text}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(text, "1 of 1 tests passed\n");
}

/// A canonical Yan Agent module over arrays of rank 1 and 2: literals in a binding, a `return`,
/// an argument and a field, a reassignment, and tuple indices.
const CANONICAL: &str = r#"class Box:
    a: Array[2, 2, int]
    tag: str

def grid(n: int) -> Array[2, 2, int]:
    return [[n, n], [n, n]]

def first(g: Array[2, 2, int]) -> int:
    return g[(0, 0)]

def make(n: int) -> Array[3, int]:
    return [n, n * 2, n * 3]

pub def main() uses io:
    bx = Box(a=[[1, 2], [3, 4]], tag="t")
    w = bx.a[(1, 0)]
    io.print(f"{w} {first([[5, 6], [7, 8]])} {grid(3)}")
    g: Array[2, 2, int] = [[1, 2], [3, 4]]
    g = [[9, 9], [9, 9]]
    c = make(2)
    gs: list[Array[2, 2, int]] = [[[1, 2], [3, 4]], g.copy()]
    io.print(f"{g} {c[1]} {gs}")
"#;

fn yan_in(dir: &std::path::Path, args: &[&str]) -> String {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{args:?}: {err}");
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn arrays_raise_back_to_what_was_written_and_elaborate_to_the_same_core() {
    let dir = common::TempDir::new("yan-literal-arrays-raise");
    std::fs::write(dir.join("m.yag"), CANONICAL).unwrap();
    assert_eq!(
        yan_in(&dir, &["view", "--as", "yag", "--strict", "m.yag"]),
        CANONICAL
    );
    let core = yan_in(&dir, &["view", "--as", "yir", "m.yag"]);
    assert!(
        core.contains("record Box { a: Array[2, 2, i64], tag: Str }"),
        "{core}"
    );
    let bare = yan_in(&dir, &["view", "--as", "yag", "--bare", "m.yag"]);
    std::fs::write(dir.join("bare.yag"), &bare).unwrap();
    let hashes = |f: &str| {
        yan_in(&dir, &["hash", f])
            .lines()
            .map(|l| l.split('\t').take(2).collect::<Vec<_>>().join("\t"))
            .collect::<Vec<_>>()
    };
    assert_eq!(hashes("m.yag"), hashes("bare.yag"), "{bare}");
    // From Yan Core alone, through Yan and through Yan Agent.
    std::fs::write(dir.join("c.yir"), &core).unwrap();
    for (surface, file) in [("yn", "r.yn"), ("yag", "r.yag")] {
        let raised = yan_in(&dir, &["view", "--as", surface, "c.yir"]);
        std::fs::write(dir.join(file), &raised).unwrap();
        let again = yan_in(&dir, &["view", "--as", "yir", file]);
        let body = |t: &str| t.lines().skip(1).collect::<Vec<_>>().join("\n");
        assert_eq!(body(&again), body(&core), "{surface}: {raised}");
    }
}
