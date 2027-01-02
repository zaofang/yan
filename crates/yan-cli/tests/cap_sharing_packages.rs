//! A capability's sharing class across a package (7.1, R342, #2371): a user `@capability`
//! trait's capability is exclusive wherever the trait is declared, so two `par` branches that
//! use it are E402 and a `par` closure or `par for` body that uses it is E417, also where the
//! trait is a sibling module's or a dependency's; a foreign library's capability is shared
//! wherever its extern block is, also where the block never reaches the module (R1064). A
//! library and a user capability that share a name keep their own classes where the modules a
//! use comes from tell them apart.

mod common;

use std::process::Command;

/// The diagnostics of `yan check src/main.yag` in a package of `files`, and whether it passed.
fn check(files: &[(&str, &str)]) -> (bool, String) {
    check_file(files, "src/main.yag")
}

/// The diagnostics of `yan check file` in a package of `files`, and whether it passed.
fn check_file<T: AsRef<[u8]> + ?Sized>(files: &[(&str, &T)], file: &str) -> (bool, String) {
    let dir = tempfile::tempdir().unwrap();
    for (rel, text) in files {
        let file = dir.path().join(rel);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    }
    let out = Command::new(common::yan())
        .args(["check", file])
        .current_dir(dir.path())
        .output()
        .unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out.status.success(), text)
}

/// The error codes `text` reports, in order.
fn codes(text: &str) -> Vec<&str> {
    text.lines()
        .filter_map(|l| l.split(|c: char| !c.is_ascii_alphanumeric()).next())
        .filter(|c| {
            c.len() == 4 && c.starts_with('E') && c[1..].bytes().all(|b| b.is_ascii_digit())
        })
        .collect()
}

fn manifest(name: &str, extra: &str) -> String {
    format!(
        "package: Package = Package(name=\"{name}\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", edition=\"next\"{extra})\n"
    )
}

/// A module that declares the user capability `counter` and two functions that use it.
const COUNTING: &str = "@capability
pub trait Counter:
    \"\"\"A counter another module's functions use.\"\"\"
    def bump(self: Self) -> int: ...

pub def one() -> int uses counter:
    \"\"\"Takes the counter, as a function that bumps it would.\"\"\"
    return 1

pub def twice(f: par Callable[[int], int]) -> int uses counter:
    \"\"\"Runs `f` from two branches.\"\"\"
    par:
        a = f(1)
        b = f(2)
    return a + b
";

/// Each form, through the module or dependency `m`: two branches, a `par` closure, a collecting
/// and a streaming `par for` body.
fn user_forms(m: &str) -> String {
    format!(
        "pub def branches() -> int uses counter:
    \"\"\"Two branches.\"\"\"
    par:
        a = {m}.one()
        b = {m}.one()
    return a + b

pub def argument() -> int uses counter:
    \"\"\"A closure passed to a `par` parameter.\"\"\"
    return {m}.twice(lambda x: {m}.one() + x)

pub def collecting(xs: list[int]) -> list[int] uses counter:
    \"\"\"A collecting `par for` body.\"\"\"
    return par [{m}.one() + x for x in xs]

pub def streaming(xs: list[int]) -> None uses counter:
    \"\"\"A streaming `par for` body.\"\"\"
    par for x in xs:
        _ = {m}.one()
"
    )
}

#[test]
fn a_user_capability_of_a_sibling_module_is_exclusive() {
    let root = manifest("@t/p", ", capabilities=[\"counter\"]");
    let main = user_forms("counting");
    let (ok, text) = check(&[
        ("package.yag", &root),
        ("src/counting.yag", COUNTING),
        ("src/main.yag", &main),
    ]);
    assert!(!ok, "{text}");
    assert_eq!(codes(&text), ["E402", "E417", "E417", "E417"], "{text}");
}

#[test]
fn a_user_capability_of_a_dependency_is_exclusive() {
    let root = manifest(
        "@t/p",
        ", capabilities=[\"counter\", \"@t/count:counter\"], members=[\"count\"], dependencies={\"count\": \"@t/count 1.0\"}",
    );
    let dep = manifest("@t/count", ", capabilities=[\"counter\"]");
    let main = user_forms("count");
    let (ok, text) = check(&[
        ("package.yag", &root),
        ("count/package.yag", &dep),
        ("count/src/lib.yag", COUNTING),
        ("src/main.yag", &main),
    ]);
    assert!(!ok, "{text}");
    assert_eq!(codes(&text), ["E402", "E417", "E417", "E417"], "{text}");
}

/// Each form, through `m`'s `ready` and `twice`, with the library capability `c`.
fn library_forms(m: &str) -> String {
    format!(
        "def branches() -> bool uses c:
    par:
        a = {m}.ready()
        b = {m}.ready()
    return a and b

def argument() -> bool uses c:
    return {m}.twice(lambda x: {m}.ready())

def collecting(xs: list[int]) -> list[bool] uses c:
    return par [{m}.ready() for x in xs]

def streaming(xs: list[int]) -> None uses c:
    par for x in xs:
        _ = {m}.ready()

pub def main() uses io, c:
    \"\"\"Runs each form once.\"\"\"
    io.print(str(branches() and argument()))
    io.print(str(collecting([1, 2])))
    streaming([1, 2])
"
    )
}

const EXTERN: &str = "unsafe extern \"C\" lib c link \"c\"
  safe getpid() -> c_int
";

const TWICE: &str = "pub twice(f: par (int) -> bool) -> bool uses c =
  par
    let a = f(1)
    let b = f(2)
  a and b
";

#[test]
fn a_library_capability_of_a_sibling_ffi_module_is_shared() {
    let root = manifest(
        "@t/p",
        ", capabilities=[\"io\", \"c\"], allow_ffi=[\"@t/p\"]",
    );
    // `ready` calls the library.
    let calling = format!("{EXTERN}\npub ready() -> bool uses c =\n  getpid() > 0\n\n{TWICE}");
    let (ok, text) = check(&[
        ("package.yag", &root),
        ("ffi/ext.yn", &calling),
        ("src/main.yag", &library_forms("ffi.ext")),
    ]);
    assert!(ok, "{text}");
    assert_eq!(codes(&text), Vec::<&str>::new(), "{text}");
    // `ready`, in a module the extern block never reaches, declares the capability and calls
    // nothing of the library.
    let declared = format!("pub ready() -> bool uses c = True\n\n{TWICE}");
    let (ok, text) = check(&[
        ("package.yag", &root),
        ("ffi/ext.yn", EXTERN),
        ("src/wrap.yn", &declared),
        ("src/main.yag", &library_forms("wrap")),
    ]);
    assert!(ok, "{text}");
    assert_eq!(codes(&text), Vec::<&str>::new(), "{text}");
}

#[test]
fn a_library_capability_of_a_dependency_is_shared() {
    let root = manifest(
        "@t/p",
        ", capabilities=[\"io\", \"c\", \"@t/sys:c\"], allow_ffi=[\"@t/sys\"], members=[\"sys\"], dependencies={\"sys\": \"@t/sys 1.0\"}",
    );
    let dep = manifest("@t/sys", ", capabilities=[\"c\"]");
    let lib = format!("pub ready() -> bool uses c = True\n\n{TWICE}");
    let (ok, text) = check(&[
        ("package.yag", &root),
        ("sys/package.yag", &dep),
        ("sys/ffi/ext.yn", EXTERN),
        ("sys/src/lib.yn", &lib),
        ("src/main.yag", &library_forms("sys")),
    ]);
    assert!(ok, "{text}");
    assert_eq!(codes(&text), Vec::<&str>::new(), "{text}");
}

/// Two `par` branches that call `m.f()`, under `uses c`.
fn branches_of(m: &str, f: &str) -> String {
    format!(
        "def branches() -> bool uses c:
    par:
        a = {m}.{f}()
        b = {m}.{f}()
    return a and b
"
    )
}

/// A module that declares the user capability `c`, named like the library `c`.
const USER_C: &str = "@capability
pub trait C:
    \"\"\"A user capability named like the library.\"\"\"
    def bump(self: Self) -> int: ...

pub def one() -> bool uses c:
    \"\"\"Takes the user capability.\"\"\"
    return True
";

#[test]
fn a_library_and_a_user_capability_of_one_name_keep_their_classes() {
    let pid = format!("{EXTERN}\npub pid() -> bool uses c =\n  getpid() > 0\n");
    // Both in one package: `lib c` in an ffi module, `trait C` in a sibling.
    let root = manifest(
        "@t/p",
        ", capabilities=[\"io\", \"c\"], allow_ffi=[\"@t/p\"]",
    );
    let library = branches_of("ffi.ext", "pid");
    let user = branches_of("caps", "one");
    let files = [
        ("package.yag", root.as_str()),
        ("ffi/ext.yn", &pid),
        ("src/caps.yag", USER_C),
        ("src/main.yag", &library),
        ("src/user.yag", &user),
    ];
    let (ok, text) = check_file(&files, "src/main.yag");
    assert!(ok, "{text}");
    let (_, text) = check_file(&files, "src/user.yag");
    assert_eq!(codes(&text), ["E402"], "{text}");
    // The library in a dependency, whose ffi modules the package never sees (R1064), and the
    // user capability in the package.
    let root = manifest(
        "@t/p",
        ", capabilities=[\"io\", \"c\", \"@t/sys:c\"], allow_ffi=[\"@t/sys\"], members=[\"sys\"], dependencies={\"sys\": \"@t/sys 1.0\"}",
    );
    let dep = manifest("@t/sys", ", capabilities=[\"c\"]");
    let library = branches_of("sys", "ready");
    let files = [
        ("package.yag", root.as_str()),
        ("sys/package.yag", &dep),
        ("sys/ffi/ext.yn", EXTERN),
        ("sys/src/lib.yn", "pub ready() -> bool uses c = True\n"),
        ("src/caps.yag", USER_C),
        ("src/main.yag", &library),
        ("src/user.yag", &user),
    ];
    let (ok, text) = check_file(&files, "src/main.yag");
    assert!(ok, "{text}");
    let (_, text) = check_file(&files, "src/user.yag");
    assert_eq!(codes(&text), ["E402"], "{text}");
    // The user capability in a dependency, the library in the package.
    let root = manifest(
        "@t/p",
        ", capabilities=[\"io\", \"c\", \"@t/cnt:c\"], allow_ffi=[\"@t/p\"], members=[\"cnt\"], dependencies={\"cnt\": \"@t/cnt 1.0\"}",
    );
    let dep = manifest("@t/cnt", ", capabilities=[\"c\"]");
    let library = branches_of("ffi.ext", "pid");
    let user = branches_of("cnt", "one");
    let files = [
        ("package.yag", root.as_str()),
        ("cnt/package.yag", &dep),
        ("cnt/src/lib.yag", USER_C),
        ("ffi/ext.yn", &pid),
        ("src/main.yag", &library),
        ("src/user.yag", &user),
    ];
    let (ok, text) = check_file(&files, "src/main.yag");
    assert!(ok, "{text}");
    let (_, text) = check_file(&files, "src/user.yag");
    assert_eq!(codes(&text), ["E402"], "{text}");
}

/// A file that cannot be read may declare the capability that is used, so the check stops with its
/// error (#4679), also where a foreign library has the name: the capability would pass as the
/// library's, which is shared.
#[test]
fn a_module_that_cannot_be_read_hides_no_capability() {
    let root = manifest("@t/p", ", capabilities=[\"c\"], allow_ffi=[\"@t/p\"]");
    let counting = "pub def one() -> bool uses c:\n    \"\"\"One.\"\"\"\n    return True\n";
    let main = branches_of("counting", "one");
    let library = "unsafe extern \"C\" lib c link \"c\"\n  safe getpid() -> c_int\n";
    let files: [(&str, &[u8]); 5] = [
        ("package.yag", root.as_bytes()),
        ("src/counting.yag", counting.as_bytes()),
        ("src/main.yag", main.as_bytes()),
        ("src/caps.yag", b"@capability\npub trait \xff"),
        ("ffi/ext.yn", library.as_bytes()),
    ];
    for files in [&files[..], &files[..4]] {
        let (ok, text) = check_file(files, "src/main.yag");
        assert!(!ok, "{text}");
        assert!(text.contains("src/caps.yag: stream did not"), "{text}");
        assert!(codes(&text).is_empty(), "{text}");
    }
}

/// A link in `src/` is the module that it leads to, and one that leads nowhere is a module that
/// cannot be read (#4679).
#[cfg(unix)]
#[test]
fn a_linked_module_hides_no_capability() {
    let root = manifest("@t/p", ", capabilities=[\"c\"], allow_ffi=[\"@t/p\"]");
    let main = branches_of("counting", "one");
    let dir = tempfile::tempdir().unwrap();
    for (rel, text) in [
        ("package.yag", &root[..]),
        (
            "src/counting.yag",
            "pub def one() -> bool uses c:\n    \"\"\"One.\"\"\"\n    return True\n",
        ),
        ("src/main.yag", &main),
        (
            "ffi/ext.yn",
            "unsafe extern \"C\" lib c link \"c\"\n  safe getpid() -> c_int\n",
        ),
    ] {
        let file = dir.path().join(rel);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    }
    let outside = tempfile::tempdir().unwrap();
    let target = outside.path().join("caps.yag");
    std::os::unix::fs::symlink(&target, dir.path().join("src/caps.yag")).unwrap();
    let check = || {
        let out = Command::new(common::yan())
            .args(["check", "src/main.yag"])
            .current_dir(dir.path())
            .output()
            .unwrap();
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
    };
    let text = check();
    assert!(text.contains("src/caps.yag: No such file"), "{text}");
    std::fs::write(&target, USER_C).unwrap();
    let text = check();
    assert_eq!(codes(&text), ["E402"], "{text}");
}
