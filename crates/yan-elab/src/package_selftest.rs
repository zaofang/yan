use super::*;

const SHAPES: &str = "pub class Rect:\n    pub w: int\n    pub h: int\n\n\
pub type Shape = Square(side: int) | Wide(rect: Rect)\n\n\
pub limit: int = 100\n\n\
pub def area(s: Shape) -> int:\n    match s:\n        case Square(side=n):\n            return n * n\n        case Wide(rect=r):\n            return r.w * r.h\n\n\
pub def clamp(n: int) -> int:\n    if n > limit:\n        return limit\n    return n\n";

const REPORT: &str = "pub def twice(r: shapes.Rect) -> int:\n    return shapes.clamp(shapes.area(shapes.Wide(rect=r))) * 2\n";

fn parse(src: &str) -> j::Module {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    m.expect("parses")
}

fn run(main: &str) -> Result<String, String> {
    let sources = [("shapes", SHAPES), ("report", REPORT)];
    let load = |n: &str| sources.iter().find(|(m, _)| *m == n).map(|(_, s)| parse(s));
    let env = PackageEnv {
        this: "main".into(),
        modules: ["main", "report", "shapes"].map(String::from).to_vec(),
        options: Vec::new(),
        deps: Vec::new(),
        load: &load,
    };
    let (y, d) = match elaborate_pkg(
        "main.yag",
        main,
        &parse(main),
        Options::default(),
        None,
        Some(&env),
    ) {
        Ok((y, _, d)) => (y, d),
        Err(u) => return Err(u.what),
    };
    assert!(d.is_empty(), "{d:?}");
    let checked = yan_check::check("main.yag", main, &y);
    assert!(checked.is_empty(), "{checked:?}\n{}", yan_core::print(&y));
    let mut out = Vec::new();
    yan_interp::run(&y, &mut out).expect("runs");
    Ok(String::from_utf8(out).expect("utf-8"))
}

#[test]
fn a_qualified_name_pulls_the_item_and_what_it_names() {
    let main =
        "pub def main() uses io:\n    io.print(str(report.twice(shapes.Rect(w=20, h=30))))\n";
    assert_eq!(run(main).as_deref(), Ok("200\n"));
}

#[test]
fn a_variant_and_a_pattern_may_be_qualified() {
    let main = "pub def main() uses io:\n    match shapes.Square(side=3):\n        case shapes.Square(side=n):\n            io.print(str(n))\n        case shapes.Wide(rect=r):\n            io.print(\"wide\")\n";
    assert_eq!(run(main).as_deref(), Ok("3\n"));
}

#[test]
fn a_local_may_share_a_module_name() {
    let main = "pub def main() uses io:\n    shapes = 4\n    io.print(str(shapes))\n";
    assert_eq!(run(main).as_deref(), Ok("4\n"));
}

#[test]
fn two_modules_declaring_one_variant_name_are_refused() {
    let main = "type Shape = Square(side: int)\n\npub def main() uses io:\n    io.print(str(shapes.area(shapes.Square(side=1))))\n";
    let err = run(main).expect_err("refused");
    assert!(err.contains("variant name `Square`"), "{err}");
}

const FFI_C: &str = "unsafe extern \"C\" lib libc link \"c\"\n  unsafe abs(x: i32) -> i32\n  unsafe labs(x: i64) -> i64\n\n\
pub magnitude(x: i32) -> i32 uses libc =\n  unsafe  -- safety: the arguments are live for the call (6.8: targets live)\n    abs(x)\n\n\
pub wide(x: i64) -> i64 uses libc =\n  unsafe  -- safety: the arguments are live for the call (6.8: targets live)\n    labs(x)\n";

fn parse_yn(src: &str) -> j::Module {
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    yan_yn::lower("t.yn", src, &ast).expect("lowers").0
}

/// `main`, a module under `src/`, elaborated beside the package's `ffi` module `ffi.c` (R1064).
fn elab_with_ffi(main: &str) -> Result<(y::Module, Vec<Diagnostic>), Unsupported> {
    let load = |n: &str| (n == "ffi.c").then(|| parse_yn(FFI_C));
    let env = PackageEnv {
        this: "main".into(),
        modules: ["main", "ffi.c"].map(String::from).to_vec(),
        options: vec![(
            "ffi.c".into(),
            ModuleOptions {
                yn: true,
                strict: true,
                ffi: true,
                library: false,
            },
        )],
        deps: Vec::new(),
        load: &load,
    };
    let opts = Options {
        strict: true,
        yn: true,
        ..Options::default()
    };
    elaborate_pkg("main.yn", main, &parse_yn(main), opts, None, Some(&env)).map(|(y, _, d)| (y, d))
}

fn codes(d: &[Diagnostic]) -> Vec<&str> {
    d.iter().map(|d| d.code.as_str()).collect()
}

#[test]
fn a_src_module_calls_a_function_of_the_package_ffi_module() {
    let main = "main() uses io, libc =\n  io.print(str(ffi.c.magnitude(-5) + ffi.c.magnitude(-2)))\n  io.print(str(ffi.c.wide(-7)))\n";
    let (y, d) = elab_with_ffi(main).unwrap_or_else(|u| panic!("{}", u.what));
    assert!(d.is_empty(), "{d:?}");
    let checked = yan_check::check("main.yn", main, &y);
    assert!(checked.is_empty(), "{checked:?}\n{}", yan_core::print(&y));
    // One block for the module's library, keeping its link name.
    let blocks: Vec<&y::Extern> = y
        .items
        .iter()
        .filter_map(|it| match &it.kind {
            y::ItemKind::Extern(x) => Some(x),
            _ => None,
        })
        .collect();
    assert_eq!(blocks.len(), 1, "{}", yan_core::print(&y));
    assert_eq!(
        (blocks[0].lib.as_str(), blocks[0].link.as_deref()),
        ("libc", Some("c"))
    );
    let mut out = Vec::new();
    yan_interp::run(&y, &mut out).expect("runs");
    assert_eq!(String::from_utf8(out).expect("utf-8"), "7\n7\n");
}

#[test]
fn ffi_code_written_in_a_src_module_is_still_refused() {
    let main = "unsafe extern \"C\" lib libc link \"c\"\n  unsafe abs(x: i32) -> i32\n\n\
main() uses io, libc =\n  io.print(str(ffi.c.magnitude(-5)))\n";
    let (_, d) = elab_with_ffi(main).unwrap_or_else(|u| panic!("{}", u.what));
    assert_eq!(codes(&d), ["E902"], "{d:?}");
    assert_eq!(d[0].span.line, 1, "{d:?}");
}

#[test]
fn a_src_module_that_calls_ffi_code_still_cannot_use_unsafe() {
    let main = "main() uses io, libc =\n  unsafe  -- safety: the arguments are live for the call (6.8: targets live)\n    io.print(str(ffi.c.magnitude(-5)))\n";
    let (_, d) = elab_with_ffi(main).unwrap_or_else(|u| panic!("{}", u.what));
    assert_eq!(codes(&d), ["E901"], "{d:?}");
    let main = "unsafe f() -> i32 uses libc =\n  ffi.c.magnitude(-5)\n\nmain() uses io =\n  io.print(\"x\")\n";
    let (_, d) = elab_with_ffi(main).unwrap_or_else(|u| panic!("{}", u.what));
    assert_eq!(codes(&d), ["E901"], "{d:?}");
}

#[test]
fn an_extern_declaration_has_its_blocks_visibility() {
    let main = "main() uses io, libc =\n  io.print(str(ffi.c.abs(-5)))\n";
    let err = elab_with_ffi(main).expect_err("refused");
    assert_eq!(err.code, Some("E287"), "{}", err.what);
}

const TRAITS: &str = "--- A trait, one built on it, a type, and impls.\n\
pkg trait Size\n  size(self) -> int\n\n\
pkg trait Big: Size\n  big(self) -> bool\n\n\
pkg type Q = { v: int }\n\n\
pkg type Unused = { u: int }\n\n\
impl Size for Q\n  size(self) -> int = self.v\n\n\
impl Big for Q\n  big(self) -> bool = self.v > 3\n\n\
impl Size for Unused\n  size(self) -> int = self.u\n\n\
pkg mk(v: int) -> Q = Q(v: v)\n";

/// `main` linked beside the module `traits`, in Yan.
fn link_traits(main: &str) -> j::Module {
    let load = |n: &str| (n == "traits").then(|| parse_yn(TRAITS));
    let env = PackageEnv {
        this: "main".into(),
        modules: ["main", "traits"].map(String::from).to_vec(),
        options: Vec::new(),
        deps: Vec::new(),
        load: &load,
    };
    let mut m = parse_yn(main);
    package::link(&mut m, &env)
        .map_err(|e| e.what)
        .expect("links");
    m
}

fn impl_heads(m: &j::Module) -> Vec<String> {
    m.items
        .iter()
        .filter_map(|it| match &it.kind {
            j::ItemKind::Impl(i) => match &i.for_ty {
                j::Type::Named { path, .. } => {
                    Some(format!("{} for {}", i.trait_.join("."), path.join(".")))
                }
                _ => None,
            },
            _ => None,
        })
        .collect()
}

#[test]
fn the_impls_of_a_linked_type_come_with_it() {
    // Main names no trait: the impls of `traits.Q` come with the type, and bring their traits;
    // the impl for `Unused`, a type main does not reach, stays out.
    let main = "pub main() uses io =\n  io.print(str(traits.mk(5).size()))\n";
    let m = link_traits(main);
    let mut heads = impl_heads(&m);
    heads.sort();
    assert_eq!(
        heads,
        ["traits.Big for traits.Q", "traits.Size for traits.Q"]
    );
    let traits: Vec<&str> = m
        .items
        .iter()
        .filter(|it| matches!(it.kind, j::ItemKind::Trait(_)))
        .map(|it| it.kind.name())
        .collect();
    assert!(
        traits.contains(&"traits.Size") && traits.contains(&"traits.Big"),
        "{traits:?}"
    );
}

#[test]
fn a_bare_supertrait_of_a_copied_trait_is_its_modules() {
    let main = "large[T: traits.Big](x: T) -> bool = x.big() and x.size() > 0\n\n\
pub main() uses io =\n  io.print(str(large(traits.mk(5))))\n";
    let m = link_traits(main);
    let supers: Vec<String> = m
        .items
        .iter()
        .filter_map(|it| match &it.kind {
            j::ItemKind::Trait(t) if t.name == "traits.Big" => Some(
                t.supers
                    .iter()
                    .filter_map(|b| match b {
                        j::Bound::Path { path, .. } => Some(path.join(".")),
                        _ => None,
                    })
                    .collect::<Vec<_>>(),
            ),
            _ => None,
        })
        .flatten()
        .collect();
    assert_eq!(supers, ["traits.Size"]);
    let mut heads = impl_heads(&m);
    heads.sort();
    assert_eq!(
        heads,
        ["traits.Big for traits.Q", "traits.Size for traits.Q"]
    );
}
