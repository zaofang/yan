//! `View[T]` and `MutView[T]` extern parameters cross as their data pointer, and a count bound
//! with `= len(v, ...)` as their common length, the same on the interpreter and native code
//! (12.5, #2191 D1 to D3).

mod common;

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static NEXT: AtomicUsize = AtomicUsize::new(0);

const MANIFEST: &str = "package: Package = Package(name=\"@t/views\", version=\"0.1.0\", yan=\"1.x\", platform=\"cli\", capabilities=[\"io\", \"c\"], allow_ffi=[\"@t/views\"])\n";

/// A libc array plus its count, a `MutView` out-parameter of `strtol`, a `@layout(c)` record
/// element and a `MutView` C fills.
const MAIN: &str = "@layout(c)
type Timespec = { sec: i64, nsec: i64 }

unsafe extern \"C\" lib c link \"c\"
  unsafe memcpy(dst: MutView[u8], src: View[u8], n: c_size = len(dst, src)) -> Ptr[c_void]
  unsafe strnlen(s: View[u8], n: c_size = len(s)) -> c_size
  unsafe strdup(s: CStr) -> Ptr[c_char]
  unsafe free(p: Ptr[c_char])
  unsafe strtol(s: Ptr[c_char], end: MutView[Ptr[c_char]], base: c_int) -> c_long
  unsafe clock_gettime(clock: c_int, ts: MutView[Timespec]) -> c_int
  unsafe pipe(fds: MutView[c_int]) -> c_int
  unsafe close(fd: c_int) -> c_int

main() uses io, c =
  unsafe
    var dst: List[u8] = [0, 0, 0]
    let src: List[u8] = [7, 8, 9]
    io.print(\"\\(ptr.addr(memcpy(&dst, src)) != 0)\")
    io.print(\"\\(dst)\")
    let s: List[u8] = [97, 98, 0, 99]
    io.print(\"\\(strnlen(s))\")
    let p = strdup(c\"42abc\")
    var end = [ptr.without_provenance[c_char](0)]
    io.print(\"\\(strtol(p, &end, 10))\")
    io.print(\"\\(ptr.addr(end[0]) - ptr.addr(p))\")
    free(p)
    var ts = [Timespec(sec: 0, nsec: -1)]
    io.print(\"\\(clock_gettime(1, &ts))\")
    io.print(\"\\(ts[0].nsec >= 0 and ts[0].nsec < 1000000000 and ts[0].sec >= 0)\")
    var fds: List[c_int] = [-1, -1]
    io.print(\"\\(pipe(&fds))\")
    io.print(\"\\(fds[0] >= 0 and fds[1] >= 0)\")
    io.print(\"\\(close(fds[0]) + close(fds[1]))\")
";

const MAIN_OUT: &str = "True\n[7, 8, 9]\n2\n42\n2\n0\nTrue\n0\nTrue\n0\n";

const KEPT: &str = "unsafe extern \"C\" lib c link \"c\"
  unsafe memcpy(dst: MutView[u8], src: View[u8], n: c_size = len(dst, src)) -> Ptr[u8]
  unsafe memchr(s: View[u8], c: c_int, n: c_size = len(s)) -> Ptr[u8]

main() uses io, c =
  unsafe
    var dst: List[u8] = [0, 0, 0]
    let src: List[u8] = [7, 8, 9]
    let p = memcpy(&dst, src)
    let q = memchr(dst, 8)
    io.print(\"\\(ptr.addr(p) == ptr.addr(dst.as_ptr()))\")
    io.print(\"\\(ptr.addr(q) - ptr.addr(p))\")
    io.print(\"\\(q.read())\")
";

const UNEQUAL: &str = "unsafe extern \"C\" lib c link \"c\"
  unsafe memcpy(dst: MutView[u8], src: View[u8], n: c_size = len(dst, src)) -> Ptr[c_void]

main() uses io, c =
  unsafe
    var dst: List[u8] = [0, 0]
    let src: List[u8] = [7, 8, 9]
    io.print(\"before\")
    io.print(\"\\(ptr.addr(memcpy(&dst, src)) != 0)\")
    io.print(\"after\")
";

const RANGE: &str = "unsafe extern \"C\" lib c link \"c\"
  unsafe strnlen(s: View[u8], n: u8 = len(s)) -> c_size

main() uses io, c =
  unsafe
    var s: List[u8] = []
    for i in range(0, 256)
      s.append(1)
    io.print(\"before\")
    io.print(\"\\(strnlen(s))\")
    io.print(\"after\")
";

/// A package holding `ffi/main.yn` with `src`; removed on drop.
struct Pkg(PathBuf);

impl Pkg {
    fn new(src: &str) -> Pkg {
        let dir = std::env::temp_dir().join(format!(
            "yan-ffi-views-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("ffi")).unwrap();
        std::fs::write(dir.join("package.yag"), MANIFEST).unwrap();
        std::fs::write(dir.join("ffi/main.yn"), src).unwrap();
        Pkg(dir)
    }

    fn file(&self) -> PathBuf {
        self.0.join("ffi/main.yn")
    }

    fn yan(&self, args: &[&str]) -> Output {
        Command::new(common::yan())
            .args(args)
            .arg(self.file())
            .output()
            .unwrap()
    }
}

impl Drop for Pkg {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

fn run_both(src: &str) -> [(Option<i32>, String, String); 2] {
    let p = Pkg::new(src);
    let r = |args: &[&str]| {
        let o = p.yan(args);
        (o.status.code(), text(&o.stdout), text(&o.stderr))
    };
    [
        r(&["run"]),
        r(&["run", "--backend", "cranelift", "--report-live"]),
    ]
}

#[test]
fn views_and_out_parameters_cross_alike_on_both_backends() {
    let [interp, native] = run_both(MAIN);
    assert_eq!(interp, (Some(0), MAIN_OUT.to_owned(), String::new()));
    assert_eq!((native.0, native.1.as_str()), (Some(0), MAIN_OUT));
    assert!(native.2.contains("live: 0"), "{native:?}");
}

/// C gets the elements themselves, so a pointer it returns into a view stays valid after the call.
/// The interpreter has no elements in memory to point to.
#[test]
fn a_pointer_c_returns_into_a_view_reads_its_element() {
    let p = Pkg::new(KEPT);
    let o = p.yan(&["run", "--backend", "cranelift"]);
    let out = (o.status.code(), text(&o.stdout), text(&o.stderr));
    assert_eq!(out, (Some(0), "True\n1\n8\n".to_owned(), String::new()));
}

/// A `bool` is C's `_Bool`: a result is its low byte, and a NULL `Option[Ptr]` is `None`.
#[test]
fn a_bool_and_an_optional_pointer_cross_alike_on_both_backends() {
    let src = "unsafe extern \"C\" lib c link \"c\"
  safe abs(n: c_int) -> bool
  safe toupper(n: bool) -> c_int
  safe getenv(name: CStr) -> Option[Ptr[c_char]]

main() uses io, c =
  io.print(\"\\(abs(-1)) \\(abs(256)) \\(toupper(True)) \\(toupper(False))\")
  match getenv(c\"YAN_NO_SUCH_VARIABLE\")
    Some(_) -> io.print(\"set\")
    None -> io.print(\"unset\")
";
    for (code, out, err) in run_both(src) {
        let want = "True False 1 0\nunset\n";
        assert_eq!((code, out.as_str()), (Some(0), want), "{err}");
    }
}

#[test]
fn unequal_bound_views_panic_before_the_call() {
    for (code, out, err) in run_both(UNEQUAL) {
        assert_eq!((code, out.as_str()), (Some(101), "before\n"), "{err}");
        assert!(err.contains("panic(contract)"), "{err}");
    }
}

#[test]
fn a_length_out_of_the_count_type_panics_before_the_call() {
    for (code, out, err) in run_both(RANGE) {
        assert_eq!((code, out.as_str()), (Some(101), "before\n"), "{err}");
        assert!(err.contains("panic(conversion)"), "{err}");
    }
}

#[test]
fn a_misused_count_is_e9xx_at_check() {
    let check = |decl: &str, call: &str| {
        let p = Pkg::new(&format!(
            "unsafe extern \"C\" lib c link \"c\"\n  {decl}\n\nmain() uses io, c =\n  unsafe\n    let s: List[u8] = [1]\n    io.print(\"\\({call})\")\n"
        ));
        let o = p.yan(&["check"]);
        text(&o.stdout) + &text(&o.stderr)
    };
    let ok = "unsafe strnlen(s: View[u8], n: c_size = len(s)) -> c_size";
    assert!(!check(ok, "strnlen(s)").contains("E922"));
    for (decl, call) in [
        (
            "unsafe strnlen(s: View[u8], n: c_size = 4) -> c_size",
            "strnlen(s)",
        ),
        (
            "unsafe strnlen(s: View[u8], n: c_size = len(t)) -> c_size",
            "strnlen(s)",
        ),
        (
            "unsafe strnlen(s: View[u8], n: f64 = len(s)) -> c_size",
            "strnlen(s)",
        ),
        (
            "unsafe strnlen(s: View[u8], n: c_size = len(s), m: c_int = len(s)) -> c_size",
            "strnlen(s)",
        ),
        (ok, "strnlen(s, 1)"),
    ] {
        let out = check(decl, call);
        assert!(out.contains("E922"), "{decl} / {call}: {out}");
    }
}
