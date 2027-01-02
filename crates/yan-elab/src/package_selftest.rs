use super::*;

const SHAPES: &str = "pub class Rect:\n    pub w: int\n    pub h: int\n\n\
pub type Shape = Square(side: int) | Wide(rect: Rect)\n\n\
pub limit: int = 100\n\n\
pub def area(s: Shape) -> int:\n    match s:\n        case Square(side=n):\n            return n * n\n        case Wide(rect=r):\n            return r.w * r.h\n\n\
pub def clamp(n: int) -> int:\n    if n > limit:\n        return limit\n    return n\n\n\
pub def only[T](take t: T) -> list[T]:\n    return [t]\n";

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

/// A type parameter of a function copied from another module does not see the module's types (#4816).
#[test]
fn a_type_may_share_a_name_with_a_type_parameter_of_another_module() {
    let main = "class T:\n    n: int\n\npub def main() uses io:\n    io.print(str(shapes.only(T(n=4).n)))\n";
    assert_eq!(run(main).as_deref(), Ok("[4]\n"));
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
pub wide(x: i64) -> i64 uses libc =\n  unsafe  -- safety: the arguments are live for the call (6.8: targets live)\n    labs(x)\n\n\
pub type Table = { base: Ptr[int] }\n\n\
unsafe impl Sync for Table  -- safety: nothing writes what `base` reaches (6.8: no races)\n\n\
pub table(xs: List[int]) -> Table = Table(base: xs.as_ptr())\n\n\
pub at(t: Table) -> int =\n  unsafe  -- safety: every caller keeps the list (6.8: targets live)\n    t.base.read()\n";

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
fn an_extern_function_named_like_a_prelude_function_is_the_one_called() {
    // #2361: the extern `abs` hides the prelude `abs`, so the call reaches the library.
    let main = "main() uses io, libc =\n  io.print(str(ffi.c.magnitude(-5)))\n";
    let (y, d) = elab_with_ffi(main).unwrap_or_else(|u| panic!("{}", u.what));
    assert!(d.is_empty(), "{d:?}");
    let core = yan_core::print(&y);
    assert!(core.contains("abs(cap libc"), "{core}");
    assert!(!core.contains("std.prelude.abs"), "{core}");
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

/// The `unsafe impl` is the ffi module's own, so the module that uses the type may be anywhere, and
/// the claim comes with the type (R1288, 6.4).
#[test]
fn a_src_module_shares_a_type_its_ffi_module_claims() {
    let main = "main() uses io =\n  let t = ffi.c.table([3])\n  par\n    let a = ffi.c.at(t)\n    let b = ffi.c.at(t)\n  io.print(str(a + b))\n";
    let (y, d) = elab_with_ffi(main).unwrap_or_else(|u| panic!("{}", u.what));
    assert!(d.is_empty(), "{d:?}");
    let checked = yan_check::check("main.yn", main, &y);
    assert!(checked.is_empty(), "{checked:?}\n{}", yan_core::print(&y));
    let main = "type T = { x: int }\n\nunsafe impl Sync for T  -- safety: it holds an integer (6.8: no races)\n\nmain() uses io =\n  io.print(str(ffi.c.at(ffi.c.table([3]))))\n";
    let (_, d) = elab_with_ffi(main).unwrap_or_else(|u| panic!("{}", u.what));
    assert_eq!(codes(&d), ["E901"], "{d:?}");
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

#[test]
fn imported_protocol_endpoints_keep_the_protocols_home() {
    let main = "def f(p: peer.P) -> None: ...\n";
    let peer = parse("pkg type P = session.protocol(\"a -> b: Send()\")\n");
    let load = |n: &str| (n == "peer").then(|| peer.clone());
    let env = PackageEnv {
        this: "main".into(),
        modules: ["main".into(), "peer".into()].to_vec(),
        options: Vec::new(),
        deps: Vec::new(),
        load: &load,
    };
    let mut linked = parse(main);
    let mut links = package::link(&mut linked, &env)
        .map_err(|e| e.what)
        .unwrap();
    let (_, _, _) = elaborate_linked(
        "main.yag",
        main,
        linked,
        Options::default(),
        None,
        &mut links,
    )
    .unwrap_or_else(|e| panic!("{}", e.what));
    let alias = &links.homes["peer.P"];
    let endpoint = &links.homes["peer.P_a_0"];
    assert_eq!(endpoint.home, alias.home);
    assert_eq!(endpoint.vis, j::Vis::Pkg);
    assert!(!package::visible(
        j::Vis::Private,
        &endpoint.home,
        &package::Home::default()
    ));
}

#[test]
fn imported_template_errors_reach_the_call_site() {
    let main = "\n\nf() -> int = origin.pick[0]()\n";
    let origin = "pub pick[n: Nat]() -> int =\n  #if n == 0\n    return \"zero\"\n  n\n";
    let load = |n: &str| (n == "origin").then(|| parse_yn(origin));
    let env = PackageEnv {
        this: "main".into(),
        modules: ["main".into(), "origin".into()].to_vec(),
        options: Vec::new(),
        deps: Vec::new(),
        load: &load,
    };
    let (core, _, ds) = elaborate_pkg(
        "main.yn",
        main,
        &parse_yn(main),
        Options::default(),
        None,
        Some(&env),
    )
    .unwrap_or_else(|e| panic!("{}", e.what));
    let d = ds
        .iter()
        .find(|d| d.code == "E272")
        .unwrap_or_else(|| panic!("{ds:?}"));
    assert_eq!(d.span.line, 3, "{d:?}");
    assert!(
        d.notes.iter().any(|n| n.contains("origin.pick:3:")),
        "{d:?}"
    );
    assert!(
        !yan_core::print(&core).contains("fn origin.pick__0"),
        "{core:?}"
    );
}

#[test]
fn reflection_does_not_assign_unknown_generated_callers_to_the_current_module() {
    let homes = package::Homes::from([
        ("record".into(), package::Declared::default()),
        ("written".into(), package::Declared::default()),
    ]);
    let access = package::reflects(&homes, &|_| false, &|_| false);
    assert!(access("written", "record", None, j::Vis::Private));
    assert!(!access(
        "__unknown_generated",
        "record",
        None,
        j::Vis::Private
    ));
    assert!(!access(
        "written",
        "record",
        Some("__unknown_generated"),
        j::Vis::Private
    ));
}

#[test]
fn explicit_codecs_do_not_grant_access_to_private_record_fields() {
    let record = "pub class Row:\n    hidden: int\n";
    let load = |n: &str| (n == "data").then(|| parse(record));
    let env = PackageEnv {
        this: "main".into(),
        modules: ["main".into(), "data".into()].to_vec(),
        options: Vec::new(),
        deps: Vec::new(),
        load: &load,
    };
    for (result, codec, schema) in [
        (
            "data.Row",
            "json.parse[data.Row](\"{}\", SCHEMA)",
            r#"{"root":{"named":"data.Row"},"defs":{"data.Row":{"rec":[{"n":"hidden","t":"int"}]}}}"#,
        ),
        (
            "list[data.Row]",
            "csv.parse[data.Row](\"\", \",\", SCHEMA)",
            r#"{"root":"data.Row","def":{"rec":[{"n":"hidden","t":"int"}]}}"#,
        ),
        (
            "data.Row",
            "cli.parse_args([], SCHEMA)",
            r#"{"name":"data.Row"}"#,
        ),
    ] {
        let codec = codec.replace("SCHEMA", &format!("{schema:?}"));
        let main = format!("def f() -> {result}:\n    return {codec}\n");
        let (_, _, ds) = elaborate_pkg(
            "main.yag",
            &main,
            &parse(&main),
            Options::default(),
            None,
            Some(&env),
        )
        .unwrap_or_else(|e| panic!("{}", e.what));
        assert!(ds.iter().any(|d| d.code == "E290"), "{codec}: {ds:?}");
    }
}

#[test]
fn a_synthetic_converter_keeps_the_implementation_modules_home() {
    let main = "id(x: origin.Target) -> origin.Target = x\n";
    let origin = "pub type Source = { n: int }\n\npub type Target = { n: int }\n\nimpl From[Source] for Target\n  convert(e: Source) -> Target = Target(n: e.n)\n";
    let load = |n: &str| (n == "origin").then(|| parse_yn(origin));
    let env = PackageEnv {
        this: "main".into(),
        modules: ["main".into(), "origin".into()].to_vec(),
        options: Vec::new(),
        deps: Vec::new(),
        load: &load,
    };
    let mut m = parse_yn(main);
    let mut links = package::link(&mut m, &env).map_err(|e| e.what).unwrap();
    let (core, _, d) = elaborate_linked("main.yn", main, m, Options::default(), None, &mut links)
        .unwrap_or_else(|e| panic!("{}", e.what));
    let def = core
        .items
        .iter()
        .find_map(|it| match &it.kind {
            y::ItemKind::Fn(f) if f.path.join(".").contains("__from_") => Some(f),
            _ => None,
        })
        .unwrap_or_else(|| panic!("{d:?}"));
    let home = &links.homes[&def.path.join(".")].home;
    assert_eq!(home.module, "origin");
}

/// `main` linked beside `shapes`, a type's module, and modules that implement traits for it.
fn link_shapes(main: &str, others: &[(&str, &str)]) -> (j::Module, Vec<String>) {
    let shapes = "pkg type R = { w: int }\n\npkg mk(w: int) -> R = R(w: w)\n";
    let load = |n: &str| match n {
        "shapes" => Some(parse_yn(shapes)),
        _ => others
            .iter()
            .find(|(name, _)| *name == n)
            .map(|(_, src)| parse_yn(src)),
    };
    let mut modules = vec!["main".to_owned(), "shapes".to_owned()];
    modules.extend(others.iter().map(|(n, _)| (*n).to_owned()));
    let env = PackageEnv {
        this: "main".into(),
        modules,
        options: Vec::new(),
        deps: Vec::new(),
        load: &load,
    };
    let mut m = parse_yn(main);
    let linked = package::linked(&m, &env);
    package::link(&mut m, &env)
        .map_err(|e| e.what)
        .expect("links");
    (m, linked)
}

#[test]
fn an_impl_in_its_traits_module_comes_with_its_type_unnamed() {
    // Main names only `shapes`: the impl `traits` writes for `shapes.R` comes with the type and
    // brings its trait (#2785), and `traits` is among the modules the link reaches.
    let main = "pub main() uses io =\n  io.print(str(shapes.mk(3).size()))\n";
    let traits = "pkg trait Size\n  size(self) -> int\n\nimpl Size for shapes.R\n  size(self) -> int = self.w\n";
    let (m, linked) = link_shapes(main, &[("traits", traits)]);
    assert_eq!(impl_heads(&m), ["traits.Size for shapes.R"]);
    assert_eq!(linked, ["shapes", "traits"]);
}

#[test]
fn an_impl_of_another_modules_trait_in_a_third_module_stays_out() {
    // Coherence puts an impl in its trait's or its type's module (10.2): `stray` holds neither,
    // so its impl is not copied for an unnamed module.
    let main = "pub main() uses io =\n  io.print(str(shapes.mk(3).w))\n";
    let traits = "pkg trait Size\n  size(self) -> int\n";
    let stray = "impl traits.Size for shapes.R\n  size(self) -> int = self.w\n";
    let (m, linked) = link_shapes(main, &[("traits", traits), ("stray", stray)]);
    assert!(impl_heads(&m).is_empty(), "{:?}", impl_heads(&m));
    assert_eq!(linked, ["shapes"]);
}

/// The modules [`package::link_pkg`] of `main` could not read, and those [`package::linked`]
/// reports, in a package of `modules` where a module with no source does not load.
fn reads(main: &str, modules: &[(&str, Option<&str>)]) -> (Vec<String>, Vec<String>) {
    let load = |n: &str| {
        modules
            .iter()
            .find(|(name, _)| *name == n)
            .and_then(|(_, src)| src.map(parse_yn))
    };
    let mut names = vec!["main".to_owned()];
    names.extend(modules.iter().map(|(n, _)| (*n).to_owned()));
    let env = PackageEnv {
        this: "main".into(),
        modules: names,
        options: Vec::new(),
        deps: Vec::new(),
        load: &load,
    };
    let m = parse_yn(main);
    (
        package::link_pkg(&m, &env).unread,
        package::linked(&m, &env),
    )
}

#[test]
fn a_module_an_item_is_needed_from_and_that_does_not_load_is_unread() {
    // `main` needs `sib.f` through `mid.g`, which it copies: the link cannot read `sib`, so the
    // driver stops `main` with `sib`'s errors (#2785).
    let main = "pub main() uses io =\n  io.print(str(mid.g()))\n";
    let mid = "pub g() -> int = sib.f()\n";
    let (unread, linked) = reads(main, &[("mid", Some(mid)), ("sib", None)]);
    assert_eq!(unread, ["sib"]);
    assert_eq!(linked, ["mid", "sib"]);
}

#[test]
fn a_module_the_impl_search_cannot_load_is_read_but_not_needed() {
    // Nothing names `traits`; the search for the impls of `shapes.R` cannot read it, so a build
    // of `main` reports its errors, but `main` does not stop on them (#2785).
    let main = "pub main() uses io =\n  io.print(str(shapes.R(w: 1).w))\n";
    let shapes = "pkg type R = { pkg w: int }\n";
    let (unread, linked) = reads(main, &[("shapes", Some(shapes)), ("traits", None)]);
    assert!(unread.is_empty(), "{unread:?}");
    assert_eq!(linked, ["shapes", "traits"]);
}

#[test]
fn a_module_that_may_declare_a_used_capability_and_does_not_load_is_unread() {
    let main = "pub f() -> int uses counter = 1\n";
    let caps = "@capability\npub trait Counter\n  bump(self: Self) -> int\n";
    let (unread, _) = reads(main, &[("caps", None)]);
    assert_eq!(unread, ["caps"]);
    // Where another module declares it, that is the one.
    let (unread, _) = reads(main, &[("other", None), ("caps", Some(caps))]);
    assert!(unread.is_empty(), "{unread:?}");
}

/// The diagnostics of `this`, elaborated in a package of `modules` (name and source each).
fn elab_in(this: &str, modules: &[(&str, &str)]) -> Vec<Diagnostic> {
    let load = |n: &str| {
        modules
            .iter()
            .find(|(name, _)| *name == n)
            .map(|(_, src)| parse_yn(src))
    };
    let env = PackageEnv {
        this: this.into(),
        modules: modules.iter().map(|(n, _)| (*n).to_owned()).collect(),
        options: Vec::new(),
        deps: Vec::new(),
        load: &load,
    };
    let src = modules.iter().find(|(n, _)| *n == this).expect("this").1;
    let opts = Options {
        yn: true,
        ..Options::default()
    };
    match elaborate_pkg("t.yn", src, &parse_yn(src), opts, None, Some(&env)) {
        Ok((_, _, d)) => d,
        Err(u) => panic!("{}", u.what),
    }
}

const SIZE: &str = "pkg trait Size\n  size(self) -> int\n";

#[test]
fn an_impl_outside_its_traits_and_types_modules_is_one_error_at_it() {
    // Main declares neither `traits.Size` nor `traits.Q`: one error at its impl, and no E220
    // against the trait's own impl (10.2, RFC 0198 D1, D3).
    let traits = "pkg trait Size\n  size(self) -> int\n\npkg type Q = { pkg v: int }\n\n\
        impl Size for Q\n  size(self) -> int = self.v\n";
    let main = "impl traits.Size for traits.Q\n  size(self) -> int = 7\n\n\
        impl traits.Size for int\n  size(self) -> int = self\n\n\
        pub main() uses io =\n  io.print(str(traits.Q(v: 5).size() + 3.size()))\n";
    let d = elab_in("main", &[("main", main), ("traits", traits)]);
    assert_eq!(codes(&d), [coherence::CODE, coherence::CODE], "{d:?}");
    assert_eq!((d[0].span.line, d[1].span.line), (1, 4));
}

#[test]
fn an_impl_in_its_traits_or_types_module_is_placed() {
    let shapes = "pkg type R = { pkg w: int }\n";
    let main = "pkg type M = { v: int }\n\nimpl traits.Size for M\n  size(self) -> int = self.v\n\n\
        pkg trait Wide\n  wide(self) -> int\n\nimpl Wide for shapes.R\n  wide(self) -> int = self.w\n\n\
        impl Wide for int\n  wide(self) -> int = self\n";
    let d = elab_in(
        "main",
        &[("main", main), ("traits", SIZE), ("shapes", shapes)],
    );
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn an_overlap_of_two_placed_impls_in_two_modules_is_reported_in_the_traits_module() {
    // Each module's link copies the other's impl; the trait's module reports the overlap, its
    // label at the type's module's impl, which carries that module for the driver (RFC 0198 D4,
    // D5).
    let traits = "pkg trait Size\n  size(self) -> int\n\nimpl Size for shapes.R\n  size(self) -> int = self.w\n";
    let shapes = "pkg type R = { pkg w: int }\n\nimpl traits.Size for R\n  size(self) -> int = 2\n";
    let modules = [("traits", traits), ("shapes", shapes)];
    let d = elab_in("traits", &modules);
    assert_eq!(codes(&d), ["E220"], "{d:?}");
    let l = &d[0].labels[0];
    assert!(l.span.is_pulled(), "{l:?}");
    assert_eq!((l.module.as_str(), l.span.unlinked().line), ("shapes", 3));
    assert!(elab_in("shapes", &modules).is_empty());
}

#[test]
fn a_signature_label_at_a_copied_trait_carries_its_module() {
    let main = "pkg type M = { v: int }\n\nimpl traits.Size for M\n  size(self) -> str = \"x\"\n";
    let d = elab_in("main", &[("main", main), ("traits", SIZE)]);
    assert_eq!(codes(&d), ["E298"], "{d:?}");
    let l = &d[0].labels[0];
    assert_eq!((l.module.as_str(), l.span.unlinked().line), ("traits", 2));
}

/// RFC 0187 D2: a copied item's own diagnostics come out of the root's elaboration with the
/// module they belong to, judged by that module's options: an attribute function of a Yan Agent
/// module applied in a Yan root is E283 there, as in its own module.
#[test]
fn a_copied_items_diagnostics_name_its_module() {
    let m1 = "@attribute\npub def tag(d: DeclInfo) -> list[Decl]:\n    \
              return [meta.const_item(d.name + \"_n\", 1)]\n";
    let load = |n: &str| (n == "m1").then(|| parse(m1));
    let env = PackageEnv {
        this: "main".into(),
        modules: ["main", "m1"].map(String::from).to_vec(),
        options: vec![("m1".into(), ModuleOptions::default())],
        deps: Vec::new(),
        load: &load,
    };
    let main = "@m1.tag\ntype Box = { v: int }\n\nmain() uses io =\n  io.print(1)\n";
    let opts = Options {
        strict: true,
        yn: true,
        ..Options::default()
    };
    let (_, _, d) = elaborate_pkg("main.yn", main, &parse_yn(main), opts, None, Some(&env))
        .expect("elaborates");
    let e283: Vec<_> = d
        .iter()
        .filter(|d| d.code == "E283")
        .map(|d| {
            (
                d.module.as_str(),
                d.span.is_pulled(),
                d.span.unlinked().line,
            )
        })
        .collect();
    assert_eq!(e283, [("m1", true, 2)], "{d:?}");
}

/// An item copied from another module keeps the spans of its own source, which may lie past the
/// ends of the lines of the module it is copied into (#1739).
#[test]
fn an_error_in_a_copied_item_reads_no_span_of_the_wrong_source() {
    let main = "f() -> int =\n  reader.size(\"a\")\n";
    let reader =
        "same(s: str) -> str = s.copy()\n\npub size(s: str) -> int =\n  len(same(same(same(s))))\n";
    let load = |n: &str| (n == "reader").then(|| parse_yn(reader));
    let env = PackageEnv {
        this: "main".into(),
        modules: ["main".into(), "reader".into()].to_vec(),
        options: Vec::new(),
        deps: Vec::new(),
        load: &load,
    };
    let strict = Options {
        strict: true,
        ..Options::default()
    };
    let (_, _, ds) = elaborate_pkg("main.yn", main, &parse_yn(main), strict, None, Some(&env))
        .unwrap_or_else(|e| panic!("{}", e.what));
    assert_eq!(
        ds.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        ["E504"]
    );
}
