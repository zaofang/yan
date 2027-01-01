//! `yan run FILE` and `yan check FILE` stop on errors in a module of the same package that the
//! file links, directly or through another module (#2785 item 4), including a module that holds
//! an impl of a linked type and that nothing names (#2785 item 1).

mod common;

use std::process::{Command, Output};

const ROOT: &str = "package: Package = Package(name=\"@t/p\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", capabilities=[\"io\"])\n";
const MAIN: &str = "pub def main() uses io:\n    io.print(str(mid.g()))\n";
const MID: &str = "pub def g() -> int:\n    \"\"\"Calls f.\"\"\"\n    return sib.f()\n";

fn linked(cmd: &str, sib: &str) -> (Output, String) {
    package(
        cmd,
        &[
            ("src/main.yag", MAIN),
            ("src/mid.yag", MID),
            ("src/sib.yag", sib),
        ],
    )
}

/// `cmd src/main.yag` in a package of `files`.
fn package(cmd: &str, files: &[(&str, &str)]) -> (Output, String) {
    package_with(&[cmd, "src/main.yag"], files)
}

/// `yan args` in a package of `files`.
fn package_with(args: &[&str], files: &[(&str, &str)]) -> (Output, String) {
    let dir = tempfile::tempdir().unwrap();
    let write = |rel: &str, text: &str| {
        let file = dir.path().join(rel);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("package.yag", ROOT);
    for (rel, text) in files {
        write(rel, text);
    }
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir.path())
        .output()
        .unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out, text)
}

const BAD: &str = "pub def f() -> int:\n    \"\"\"One.\"\"\"\n    return 1 + \"a\"\n";
const GOOD: &str = "pub def f() -> int:\n    \"\"\"One.\"\"\"\n    return 1\n";

#[test]
fn run_stops_on_an_error_in_a_module_it_links() {
    let (out, text) = linked("run", BAD);
    assert!(!out.status.success(), "{text}");
    let line = text.lines().find(|l| l.starts_with("E201")).expect(&text);
    assert!(line.contains("src/sib.yag"), "{text}");
    assert!(!text.lines().any(|l| l == "1"), "{text}");
}

#[test]
fn check_of_the_file_reports_it() {
    let (out, text) = linked("check", BAD);
    assert!(!out.status.success(), "{text}");
    assert!(
        text.lines()
            .any(|l| l.starts_with("E201") && l.contains("src/sib.yag")),
        "{text}"
    );
}

#[test]
fn a_clean_linked_module_runs() {
    let (out, text) = linked("run", GOOD);
    assert!(out.status.success(), "{text}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "1\n");
}

const SHAPES_MAIN: &str = "pub def main() uses io:\n    io.print(str(shapes.mk(3).size()))\n";
const SHAPES: &str = "pub class R:\n    pub w: int\n\npub def mk(w: int) -> R:\n    \"\"\"An R.\"\"\"\n    return R(w=w)\n";

fn traits(body: &str) -> String {
    format!(
        "pub trait Size:\n    def size(self: Self) -> int: ...\n\nimpl Size for shapes.R:\n    def size(self: Self) -> int:\n        return {body}\n"
    )
}

#[test]
fn an_impl_in_its_traits_module_serves_a_file_that_names_only_the_type() {
    let t = traits("self.w");
    let files = [
        ("src/main.yag", SHAPES_MAIN),
        ("src/shapes.yag", SHAPES),
        ("src/traits.yag", t.as_str()),
    ];
    let (out, text) = package("run", &files);
    assert!(out.status.success(), "{text}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "3\n");
}

#[test]
fn run_stops_on_an_error_in_that_impl() {
    let t = traits("self.w + \"a\"");
    let files = [
        ("src/main.yag", SHAPES_MAIN),
        ("src/shapes.yag", SHAPES),
        ("src/traits.yag", t.as_str()),
    ];
    let (out, text) = package("run", &files);
    assert!(!out.status.success(), "{text}");
    assert!(
        text.lines()
            .any(|l| l.starts_with('E') && l.contains("src/traits.yag")),
        "{text}"
    );
    assert!(!text.lines().any(|l| l == "3"), "{text}");
}

#[test]
fn check_reports_a_linked_modules_front_end_error_once() {
    let (out, text) = linked("check", "pub def f() -> int:\n    return (1\n");
    assert!(!out.status.success(), "{text}");
    let errors: Vec<&str> = text
        .lines()
        .filter(|l| l.starts_with('E') && l.contains("src/sib.yag"))
        .collect();
    assert!(!errors.is_empty(), "{text}");
    let mut unique = errors.clone();
    unique.dedup();
    assert_eq!(errors, unique, "{text}");
}

#[test]
fn check_fails_on_a_linked_error_whatever_the_cap() {
    let files = [
        ("src/main.yag", MAIN),
        ("src/mid.yag", MID),
        ("src/sib.yag", BAD),
    ];
    let (out, text) = package_with(&["check", "--max-errors", "0", "src/main.yag"], &files);
    assert!(!out.status.success(), "{text}");
}

/// The error lines of `text`, which must each be in one of `files`.
fn errors_in<'t>(text: &'t str, files: &[&str]) -> Vec<&'t str> {
    let errors: Vec<&str> = text.lines().filter(|l| l.starts_with('E')).collect();
    for l in &errors {
        assert!(files.iter().any(|f| l.contains(f)), "{text}");
    }
    errors
}

/// A package whose `traits` module, which nothing names, does not parse.
const TRAITS_STOPPED: [(&str, &str); 3] = [
    ("src/main.yag", SHAPES_MAIN),
    ("src/shapes.yag", SHAPES),
    (
        "src/traits.yag",
        "pub trait Size:\n    def size(self: Self) -> int: ...\n\nimpl Size for shapes.R:\n    def size(self: Self) -> int:\n        return (self.w\n",
    ),
];

#[test]
fn check_reports_a_trait_module_that_does_not_parse_though_nothing_names_it() {
    // The search for the impls of `shapes.R` cannot read `traits`: its errors are reported, and
    // the method `main` then misses is not, since `traits` may hold it (#2785, #3862).
    let (out, text) = package("check", &TRAITS_STOPPED);
    assert!(!out.status.success(), "{text}");
    let errors = errors_in(&text, &["src/main.yag", "src/traits.yag"]);
    assert!(
        errors.iter().any(|l| l.contains("src/traits.yag")),
        "{text}"
    );
    assert!(errors.iter().all(|l| !l.contains("src/main.yag")), "{text}");
}

#[test]
fn run_reports_a_trait_module_that_does_not_parse_and_no_miss_it_may_answer() {
    // `main` stops on the missing method without reporting it, and `run` reports why it is
    // missing (#2785, #3862).
    let (out, text) = package("run", &TRAITS_STOPPED);
    assert!(!out.status.success(), "{text}");
    let errors = errors_in(&text, &["src/main.yag", "src/traits.yag"]);
    assert!(
        errors.iter().any(|l| l.contains("src/traits.yag")),
        "{text}"
    );
    assert!(errors.iter().all(|l| !l.contains("src/main.yag")), "{text}");
}

#[test]
fn a_module_reached_through_another_that_does_not_parse_stops_the_run_with_its_errors() {
    // `main` copies `mid.g`, which needs `sib.f`: `main` stops with `sib`'s errors, once each,
    // and no follow-on error at `mid.g` (#2785).
    let (out, text) = linked("run", "pub def f() -> int:\n    return (1\n");
    assert!(!out.status.success(), "{text}");
    let errors = errors_in(&text, &["src/sib.yag"]);
    assert!(!errors.is_empty(), "{text}");
    let mut unique = errors.clone();
    unique.dedup();
    assert_eq!(errors, unique, "{text}");
}

#[test]
fn run_quotes_a_linked_modules_error_as_check_does() {
    // A copy `mid` carries of `sib`'s error gives way to `sib`'s own report, whose quote is
    // grown against `sib`'s text (R293), so `run` and `check` print the same lines (#2785).
    let sib = "pub def f() -> int:\n    return (1\n";
    let (_, run) = linked("run", sib);
    let (_, check) = linked("check", sib);
    assert_eq!(
        errors_in(&run, &["src/sib.yag"]),
        errors_in(&check, &["src/sib.yag"]),
        "{run}\n{check}"
    );
}

#[test]
fn run_reports_a_linked_modules_errors_beside_the_files_own() {
    // `run` reports what `check FILE` reports, also when the file itself has errors (#2785).
    let main = "pub def main() uses io:\n    io.print(str(mid.g() + \"a\"))\n";
    let files = [
        ("src/main.yag", main),
        ("src/mid.yag", MID),
        ("src/sib.yag", BAD),
    ];
    let (out, text) = package("run", &files);
    assert!(!out.status.success(), "{text}");
    let errors = errors_in(&text, &["src/main.yag", "src/sib.yag"]);
    assert!(errors.iter().any(|l| l.contains("src/main.yag")), "{text}");
    assert!(errors.iter().any(|l| l.contains("src/sib.yag")), "{text}");
}

#[test]
fn a_package_check_reports_each_error_of_a_module_that_does_not_parse_once() {
    // `main` and `mid` both stop with `sib`'s errors, which `sib`'s own check reports too: a
    // check of the package gives each once (#2785).
    let files = [
        ("src/main.yag", MAIN),
        ("src/mid.yag", MID),
        ("src/sib.yag", "pub def f() -> int:\n    return (1\n"),
    ];
    let (out, text) = package_with(&["check"], &files);
    assert!(!out.status.success(), "{text}");
    // An error is its code and place, the first two words of its line.
    let mut places: Vec<Vec<&str>> = text
        .lines()
        .filter(|l| l.starts_with('E') && l.contains("src/sib.yag"))
        .map(|l| l.split(' ').take(2).collect())
        .collect();
    assert!(!places.is_empty(), "{text}");
    let n = places.len();
    places.sort();
    places.dedup();
    assert_eq!(places.len(), n, "{text}");
}

#[test]
fn check_reports_an_error_in_a_linked_items_body_once() {
    // The linked module's own check gives the cause; the root's copy of the item does not give
    // it again (#3858).
    let files = [
        (
            "src/main.yn",
            "pub main() uses io =\n  io.print(str(conv.parse(3)))\n",
        ),
        (
            "src/conv.yn",
            "--- C.\npkg bad(n: int) -> int = \"no\"\n\npkg parse(n: int) -> int = bad(n)\n",
        ),
    ];
    let (out, text) = package_with(&["check", "src/main.yn"], &files);
    assert!(!out.status.success(), "{text}");
    let errors: Vec<&str> = text.lines().filter(|l| l.starts_with('E')).collect();
    assert_eq!(errors.len(), 1, "{text}");
    assert!(errors[0].contains("src/conv.yn"), "{text}");
}

#[test]
fn check_reports_an_error_in_a_linked_from_impl_once() {
    // The copied impl's function names its type qualified by the module, the home module does
    // not; the error is still reported once (#3882).
    let files = [
        (
            "src/main.yn",
            "pub main() uses io =\n  io.print(str(conv.parse(3)))\n",
        ),
        (
            "src/conv.yn",
            "--- C.\npkg type Oops = { code: int }\n\nimpl From[Oops] for int\n  convert(e: Oops) -> int = \"no\"\n\npkg parse(n: int) -> int = n\n",
        ),
    ];
    let (out, text) = package_with(&["check", "src/main.yn"], &files);
    assert!(!out.status.success(), "{text}");
    let e201: Vec<&str> = text.lines().filter(|l| l.starts_with("E201")).collect();
    assert_eq!(e201.len(), 1, "{text}");
    assert!(e201[0].contains("src/conv.yn:5:"), "{text}");
}

const DEP_ROOT: &str = "package: Package = Package(name=\"@t/p\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", edition=\"next\", capabilities=[\"io\"], members=[\"sz\", \"ext\"], dependencies={\"sz\": \"@t/sz 1.0\", \"ext\": \"@t/ext 1.0\"})\n";
const SZ: &str = "package: Package = Package(name=\"@t/sz\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", edition=\"next\", capabilities=[])\n";
const SZ_LIB: &str = "--- A trait, a type with its impl and a function.\npub trait Size\n  size(self) -> int\n\npub type Q = { pub v: int }\n\nimpl Size for Q\n  size(self) -> int = self.v\n\npub two() -> int = 2\n";
const EXT_LIB: &str = "--- Ext.\npub one() -> int = 1\n";
const NO_PARSE: &str = "pub junk( = \n";

/// `run src/main.yn` in a package with dependencies `sz` and `ext`, where `ext`'s manifest is
/// `ext` and its module `junk` does not parse.
fn with_broken_dependency(main: &str, ext: &str) -> (Output, String) {
    package_with(
        &["run", "src/main.yn"],
        &[
            ("package.yag", DEP_ROOT),
            ("src/main.yn", main),
            ("sz/package.yag", SZ),
            ("sz/src/lib.yn", SZ_LIB),
            ("ext/package.yag", ext),
            ("ext/src/lib.yn", EXT_LIB),
            ("ext/src/junk.yn", NO_PARSE),
        ],
    )
}

const EXT: &str = "package: Package = Package(name=\"@t/ext\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", edition=\"next\", capabilities=[])\n";
const EXT_ON_SZ: &str = "package: Package = Package(name=\"@t/ext\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", edition=\"next\", capabilities=[], dependencies={\"sz\": \"@t/sz 1.0\"})\n";
const USES_SZ: &str = "pub main() uses io =\n  io.print(str(sz.Q(v: 5).size()))\n";

#[test]
fn a_dependency_module_that_cannot_hold_an_impl_of_a_linked_type_is_not_read() {
    // `ext` cannot name `sz.Q`, so the search for its impls does not read `ext.junk` (#3818).
    let (out, text) = with_broken_dependency(USES_SZ, EXT);
    assert!(out.status.success(), "{text}");
    assert_eq!(text.trim(), "5", "{text}");
    let (out, text) =
        with_broken_dependency("pub main() uses io =\n  io.print(\"hi\")\n", EXT_ON_SZ);
    assert!(out.status.success(), "{text}");
    assert_eq!(text.trim(), "hi", "{text}");
    // A linked function of `sz` links no type an impl of `ext` could be for.
    let (out, text) = with_broken_dependency(
        "pub main() uses io =\n  io.print(str(sz.two()))\n",
        EXT_ON_SZ,
    );
    assert!(out.status.success(), "{text}");
    assert_eq!(text.trim(), "2", "{text}");
}

#[test]
fn a_dependency_module_that_could_hold_an_impl_of_a_linked_type_fails_the_run() {
    // `ext` depends on `sz`, so `ext.junk` could give `sz.Q` a method (R1476, R1477).
    let (out, text) = with_broken_dependency(USES_SZ, EXT_ON_SZ);
    assert!(!out.status.success(), "{text}");
    assert!(
        text.lines()
            .any(|l| l.starts_with("E102") && l.contains("ext/src/junk.yn")),
        "{text}"
    );
}

/// A variant named like its sum is its constructor in a module other than the file, where the
/// sum's own name is qualified: in `fail`, in a pattern, written `Sum.V`, and from the file.
#[test]
fn a_variant_named_like_its_sum_is_a_constructor_in_a_sibling() {
    let sib = "pkg type Bad = Bad(n: int) | Other()
type Only = Only(k: int)

pkg def f(n: int) -> int fail Bad:
    if n > 2:
        fail Bad(n)
    b = Bad.Bad(n)
    match b:
        case Bad(k):
            return only(k)
        case Other():
            return 0

def only(n: int) -> int:
    match Only(n):
        case Only(k):
            return k * 10
";
    let main = "def g(n: int) -> int fail sib.Bad:
    return sib.f(n)?

pub def main() uses io:
    io.print(f\"{g(1) else -1} {g(5) else -1} {sib.Bad(6)}\")
";
    for backend in ["interp", "machine", "cranelift"] {
        let (out, text) = package_with(
            &["--backend", backend, "run", "src/main.yag"],
            &[("src/main.yag", main), ("src/sib.yag", sib)],
        );
        assert!(out.status.success(), "{backend}: {text}");
        assert_eq!(text, "10 -1 Bad(n=6)\n", "{backend}");
    }
}
