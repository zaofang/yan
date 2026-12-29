//! Every std capability is one a program cannot make from bytes (6.7 item 9): reading one through
//! a `Ptr` panics `forged`, and `--ub` reports `ub(9)`. MIR kept its own list of ten capabilities,
//! so a forged `Sched` or `Cluster` ran on (#4437); it now asks the std registry. A program's own
//! type of the same name is no capability and reads as written.

mod common;

use std::process::Command;

const ENGINES: [&[&str]; 5] = [
    &[],
    &["--opt"],
    &["--ub"],
    &["--backend", "machine"],
    &["--backend", "cranelift"],
];

fn forge(t: &str) -> String {
    format!(
        "main() uses io =\n  var xs: List[u8] = [0, 0, 0, 0, 0, 0, 0, 0]\n  let p = xs.as_ptr()\n  \
         unsafe  -- safety: none (6.8: targets live)\n    let f = p.cast[{t}]().read()\n    \
         io.print(\"got\")\n"
    )
}

const OWN: &str = r#"module own

record Sched { a: i64 }

record Cluster { b: i64 }

fn main(cap io: Io) -> Unit {
    var xs: List[i64] = std.list.new[i64]()
    std.list.append[i64](inout xs, sink 7)
    std.list.append[i64](inout xs, sink 9)
    let p: Ptr[i64] = std.ptr.as_ptr[i64](let xs)
    unsafe {
        let q: Ptr[Sched] = std.ptr.cast[i64, Sched](let p)
        let s: Sched = std.ptr.read[Sched](let q)
        let sa: i64 = s.a
        let at: Str = std.fmt.show[i64](let sa)
        std.io.print(cap io, let at)
        let r: Ptr[Cluster] = std.ptr.cast[i64, Cluster](let p)
        let c: Cluster = std.ptr.read[Cluster](let r)
        let cb: i64 = c.b
        let bt: Str = std.fmt.show[i64](let cb)
        std.io.print(cap io, let bt)
    }
    ret ()
}
"#;

/// Writes `src` as `ffi/<file>` (6.8: `unsafe` lives in an ffi module) and runs it on each engine.
fn on_engines(name: &str, file: &str, src: &str, check: impl Fn(&[&str], i32, &str, &str)) {
    let dir = common::TempDir::new(&format!("yan-forged-capability-{name}"));
    let ffi = dir.join("ffi");
    std::fs::create_dir_all(&ffi).unwrap();
    let path = ffi.join(file);
    std::fs::write(&path, src).unwrap();
    for flags in ENGINES {
        let out = Command::new(common::yan())
            .arg("run")
            .args(flags)
            .arg(&path)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        check(flags, out.status.code().unwrap_or(-1), &stdout, &stderr);
    }
}

#[test]
fn every_std_capability_read_from_bytes_is_forged() {
    for t in ["Sched", "Cluster", "Fs"] {
        on_engines(t, "forge.yn", &forge(t), |flags, code, stdout, stderr| {
            assert_eq!(code, 101, "{t} {flags:?}: {stderr}");
            assert_eq!(stdout, "", "{t} {flags:?}");
            let want = if flags == ["--ub"] {
                "ub(9)"
            } else {
                "panic(forged)"
            };
            assert!(stderr.contains(want), "{t} {flags:?}: {stderr}");
        });
    }
}

#[test]
fn a_programs_own_type_named_like_a_capability_reads_as_written() {
    on_engines("own", "own.yir", OWN, |flags, code, stdout, stderr| {
        assert_eq!(code, 0, "{flags:?}: {stderr}");
        assert_eq!(stdout, "7\n7\n", "{flags:?}");
    });
}
