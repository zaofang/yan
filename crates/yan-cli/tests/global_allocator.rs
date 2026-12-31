//! `core.mem.Global` is the process's heap (5.5, R1286), and `--ub` holds every allocator to the
//! contracts of its trait (R1284).

mod common;

use std::path::Path;
use std::process::{Command, Output};

/// A block grows and shrinks with its first bytes kept, an alignment above a page's is served, and
/// a request no heap can serve fails.
const GLOBAL: &str = r#"main() uses io =
  let a = Global()
  let p = mem.allocate(a, size: 4, align: 4) else return
  unsafe  -- safety: each block is live, of the size given, until it moves or is freed (6.8: targets live)
    for i in range(4)
      p.offset(i).write((i + 1) as u8)
    let q = mem.reallocate(a, p, size: 4, align: 4, new_size: 4096) else return
    q.offset(4095).write(9)
    io.print("\(q.read()) \(q.offset(3).read()) \(q.offset(4095).read())")
    let r = mem.reallocate(a, q, size: 4096, align: 4, new_size: 2) else return
    io.print("\(r.offset(1).read())")
    mem.deallocate(a, r, size: 2, align: 4)
  let w = mem.allocate(a, size: 100, align: 8192) else return
  io.print("\(w.addr() % 8192)")
  unsafe  -- safety: w is a live block of 100 bytes (6.8: targets live)
    mem.deallocate(a, w, size: 100, align: 8192)
  let huge = mem.allocate(a, size: 4611686018427387904, align: 8) else e ->
    io.print("no room")
    return
  io.print("unreachable")
"#;

/// An allocator over one buffer that gives `at` bytes past its start and says `grows` to a resize.
const FIXED: &str = r#"type Fixed = { base: Ptr[u8], at: int, grows: bool }

unsafe impl Allocator for Fixed  -- safety: wrong in the ways the test asks for (6.8: targets live)
  alloc(self, size: int, align: int) -> Ptr[u8] fail OutOfMemory =
    self.base.offset(self.at)
  unsafe resize(self, block: Ptr[u8], size: int, align: int, new_size: int) -> bool =
    self.grows
  unsafe free(self, block: Ptr[u8], size: int, align: int) =
    return

main() =
  let words = [0, 0, 0, 0]
  let base = words.as_ptr().cast[u8]()
"#;

fn yan(dir: &Path, args: &[&str]) -> Output {
    let mut c = Command::new(common::yan());
    c.args(args).current_dir(dir).output().unwrap()
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

#[test]
fn global_is_the_heap_on_every_backend() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("ffi")).unwrap();
    std::fs::write(dir.path().join("ffi/g.yn"), GLOBAL).unwrap();
    let built = yan(dir.path(), &["build", "ffi/g.yn", "-o", "g"]);
    assert!(built.status.success(), "{built:?}");
    let native = Command::new(dir.path().join("g"))
        .env("YAN_REPORT_LIVE", "1")
        .output()
        .unwrap();
    assert!(text(&native.stderr).ends_with("live: 0\n"), "{native:?}");
    for out in [
        native,
        yan(dir.path(), &["run", "ffi/g.yn"]),
        yan(dir.path(), &["run", "--ub=deny-leaks", "ffi/g.yn"]),
    ] {
        assert_eq!(text(&out.stdout), "1 4 9\n2\n0\nno room\n", "{out:?}");
        assert!(out.status.success(), "{out:?}");
    }
}

#[test]
fn a_broken_allocator_contract_is_reported() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("ffi")).unwrap();
    let ub = |at: usize, grows: &str, body: &str| {
        let head = format!("  let a = Fixed(base: base, at: {at}, grows: {grows})\n");
        std::fs::write(dir.path().join("ffi/a.yn"), format!("{FIXED}{head}{body}")).unwrap();
        let out = yan(dir.path(), &["run", "--ub", "ffi/a.yn"]);
        let err = text(&out.stderr);
        err.lines()
            .find(|l| l.starts_with("ub(") || l.starts_with('E'))
            .unwrap_or("clean")
            .to_owned()
    };
    let take = "  let p = mem.allocate(a, size: 8, align: 8) else return\n";
    let unsafe_ = "  unsafe  -- safety: wrong on purpose (6.8: targets live)\n    ";
    let give = |size: usize, align: usize| {
        format!("{take}{unsafe_}mem.deallocate(a, p, size: {size}, align: {align})\n")
    };
    let resized = |then: &str| {
        format!(
            "{take}{unsafe_}let q = mem.reallocate(a, p, size: 8, align: 8, new_size: 16) else return\n    {then}\n"
        )
    };
    for (at, grows, body, want) in [
        (0, "False", give(8, 8), "clean"),
        (
            4,
            "False",
            take.to_owned(),
            "ub(17): the `Allocator` of `Fixed` returned a block that is not aligned to 8",
        ),
        (
            32,
            "False",
            take.to_owned(),
            "ub(17): the `Allocator` of `Fixed` returned a block of 8 bytes that is not inside one live allocation",
        ),
        (
            0,
            "False",
            give(8, 4),
            "ub(16): a call of an allocator breaks its contract: `free` of a block of 8 bytes aligned to 8 as one of 8 aligned to 4",
        ),
        (
            0,
            "False",
            format!(
                "{}    mem.deallocate(a, p, size: 8, align: 8)\n",
                give(8, 8)
            ),
            "ub(16): a call of an allocator breaks its contract: `free` of a block that this allocator does not hold",
        ),
        (
            0,
            "False",
            "  let p = a.alloc(size: 0, align: 8) else return\n".to_owned(),
            "ub(16): a call of an allocator breaks its contract: the size is not positive",
        ),
        (
            0,
            "False",
            "  let p = a.alloc(size: 8, align: 3) else return\n".to_owned(),
            "ub(16): a call of an allocator breaks its contract: the alignment 3 is no power of two",
        ),
        // The block grew in place, so it has its new size from then on.
        (
            0,
            "True",
            resized("mem.deallocate(a, q, size: 16, align: 8)"),
            "clean",
        ),
        (
            0,
            "True",
            resized("mem.deallocate(a, q, size: 8, align: 8)"),
            "ub(16): a call of an allocator breaks its contract: `free` of a block of 16 bytes aligned to 8 as one of 8 aligned to 8",
        ),
        // The default `remap` asks for a second block while the first is live.
        (
            0,
            "False",
            resized("return"),
            "ub(17): the `Allocator` of `Fixed` returned a block that overlaps a live one",
        ),
    ] {
        assert_eq!(ub(at, grows, &body), want, "{body}");
    }
}

/// The impl of `Global` is std's code, so a module outside `ffi` may name the type.
#[test]
fn an_ordinary_module_names_global() {
    let dir = tempfile::tempdir().unwrap();
    let src = "main() =\n  let g = Global()\n  let h = g\n  io.print(\"named\")\n";
    std::fs::write(dir.path().join("a.yn"), src).unwrap();
    for backend in ["interp", "cranelift"] {
        let out = yan(dir.path(), &["run", "--backend", backend, "a.yn"]);
        assert_eq!(text(&out.stdout), "named\n", "{out:?}");
    }
}
