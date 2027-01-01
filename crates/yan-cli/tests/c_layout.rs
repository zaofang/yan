//! The size, alignment and field offsets that `core.mem` gives a `@layout(c)` record are the C
//! compiler's (5.2, RFC 0083 D8, #1524 item 4), for the host, `--target wasm32` (#4697) and
//! `--target thumbv6m` (#4745):
//! each compiler gives them for the same generated records.
#![cfg(unix)]

mod common;

use std::fmt::Write;
use std::path::Path;
use std::process::{Command, Output};

/// The scalars that cross, in Yan and in C.
const SCALARS: [(&str, &str); 15] = [
    ("bool", "_Bool"),
    ("i8", "int8_t"),
    ("u8", "uint8_t"),
    ("i16", "int16_t"),
    ("u16", "uint16_t"),
    ("i32", "int32_t"),
    ("u32", "uint32_t"),
    ("i64", "int64_t"),
    ("u64", "uint64_t"),
    ("f32", "float"),
    ("f64", "double"),
    ("Ptr[u8]", "uint8_t *"),
    ("Ptr[u8]?", "uint8_t *"),
    ("c_long", "long"),
    ("c_size", "size_t"),
];

/// A fixed sequence, so a failure names the same record in every run.
struct Draw(u64);

impl Draw {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) as usize % n
    }
}

/// The records in Yan, with a `main` that prints a line of figures for each, and in C, with every
/// figure in the array `v`.
fn records() -> (String, String) {
    let (mut yan, mut c) = (
        String::new(),
        String::from("#include <stddef.h>\n#include <stdint.h>\n"),
    );
    let mut main = String::from("\nmain() uses io =\n");
    let mut v = String::new();
    let mut d = Draw(20261230);
    for r in 0..64 {
        let (attr, c_attr) = match d.below(6) {
            0 => {
                let n = 1 << d.below(3);
                (
                    format!("c, packed({n})"),
                    format!("#pragma pack(push, {n})\n"),
                )
            }
            1 => (format!("c, align({})", 16 << d.below(2)), String::new()),
            _ => ("c".to_owned(), String::new()),
        };
        let aligned = attr
            .strip_prefix("c, align(")
            .map(|a| a.trim_end_matches(')').to_owned());
        let (mut fields, mut c_fields) = (Vec::new(), String::new());
        let (mut show, mut offs) = (String::new(), String::new());
        for f in 0..1 + d.below(6) {
            let (ty, c_ty) = match d.below(4) {
                0 if r > 0 => {
                    let inner = d.below(r);
                    (format!("R{inner}"), format!("struct R{inner}"))
                }
                _ => {
                    let (y, c) = SCALARS[d.below(SCALARS.len())];
                    (y.to_owned(), c.to_owned())
                }
            };
            fields.push(format!("f{f}: {ty}"));
            write!(c_fields, " {c_ty} f{f};").unwrap();
            write!(show, " \\(mem.offset_of(R{r}, \"f{f}\"))").unwrap();
            write!(offs, "offsetof(struct R{r}, f{f}), ").unwrap();
        }
        writeln!(
            yan,
            "@layout({attr})\ntype R{r} = {{ {} }}\n",
            fields.join(", ")
        )
        .unwrap();
        writeln!(
            main,
            "  io.print(\"R{r} \\(mem.size_of(R{r})) \\(mem.align_of(R{r})){show}\")"
        )
        .unwrap();
        let align = aligned.map_or(String::new(), |a| format!(" __attribute__((aligned({a})))"));
        let pop = if c_attr.is_empty() {
            ""
        } else {
            "\n#pragma pack(pop)"
        };
        writeln!(c, "{c_attr}struct R{r} {{{c_fields} }}{align};{pop}").unwrap();
        write!(v, "sizeof(struct R{r}), _Alignof(struct R{r}), {offs}").unwrap();
    }
    writeln!(c, "const unsigned v[] = {{ {v}}};").unwrap();
    (yan + &main, c)
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

fn write(dir: &Path, file: &str, text: &str) -> std::path::PathBuf {
    let ffi = dir.join("ffi");
    std::fs::create_dir_all(&ffi).unwrap();
    let path = ffi.join(file);
    std::fs::write(&path, text).unwrap();
    path
}

/// The output of `yan run` of `src` with `args`.
fn yan(args: &[&str], src: &Path) -> Output {
    let mut run = Command::new(common::yan());
    run.arg("run").args(args).arg(src).output().unwrap()
}

/// The figures of each record in turn, without its name.
fn figures(o: &Output) -> Vec<u64> {
    assert!(o.status.success(), "{}", text(&o.stderr));
    let out = text(&o.stdout);
    let words = out.lines().flat_map(|l| l.split(' ').skip(1));
    words.map(|w| w.parse().unwrap()).collect()
}

#[test]
fn a_c_record_lies_as_the_c_compiler_lays_it_out() {
    let (y, c) = records();
    let dir = tempfile::tempdir().unwrap();
    let main = "#include <stdio.h>\nint main(void) {\n    \
                for (unsigned i = 0; i < sizeof v / sizeof *v; i++) printf(\"%u\\n\", v[i]);\n}\n";
    let (src, csrc) = (
        write(dir.path(), "layouts.yn", &y),
        write(dir.path(), "layouts.c", &format!("{c}{main}")),
    );
    let exe = dir.path().join("layouts");
    let mut cc = Command::new("cc");
    assert!(cc.arg("-o").args([&exe, &csrc]).status().unwrap().success());
    let want = text(&Command::new(&exe).output().unwrap().stdout);
    let want: Vec<u64> = want.lines().map(|l| l.parse().unwrap()).collect();
    assert_eq!(figures(&yan(&[], &src)), want);
}

/// clang evaluates the array itself, so nothing has to run.
#[test]
fn a_c_record_lies_as_clang_lays_it_out_for_each_target() {
    for (target, clang) in [
        ("wasm32", "--target=wasm32"),
        ("thumbv6m", "--target=thumbv6m-none-eabi"),
    ] {
        lies_as_clang_lays_it_out(target, clang);
    }
}

fn lies_as_clang_lays_it_out(target: &str, clang_target: &str) {
    let (y, c) = records();
    let dir = tempfile::tempdir().unwrap();
    let (src, csrc) = (
        write(dir.path(), "layouts.yn", &y),
        write(dir.path(), "layouts.c", &c),
    );
    let mut clang = Command::new("clang");
    clang.args([clang_target, "-ffreestanding", "-S", "-emit-llvm"]);
    let ir = clang.args(["-o", "-"]).arg(&csrc).output().expect("clang");
    assert!(ir.status.success(), "{}", text(&ir.stderr));
    let ir = text(&ir.stdout);
    let array = ir.lines().find(|l| l.starts_with("@v = ")).expect("`v`");
    let values = array
        .split_once("] [")
        .unwrap()
        .1
        .split_once(']')
        .unwrap()
        .0;
    let of = |v: &str| v.trim().strip_prefix("i32 ").unwrap().parse().unwrap();
    let want: Vec<u64> = values.split(',').map(of).collect();
    let got = figures(&yan(&["--target", target], &src));
    assert_eq!(got, want, "{target}");
    assert_ne!(got, figures(&yan(&[], &src)), "the target changes nothing");
}

/// A C list whose nodes hold pointers, one of them optional.
fn nodes() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/layout/ffi/c_nodes.yn")
}

/// Only the size of a node differs: 24 bytes with 8-byte pointers and 12 with 4-byte ones.
#[test]
fn a_program_with_pointers_in_records_runs_for_wasm32() {
    let src = nodes();
    for (target, node) in [("host", 24), ("wasm32", 12)] {
        for ub in [&[][..], &["--ub"]] {
            let o = yan(&[&["--target", target], ub].concat(), &src);
            assert_eq!(
                text(&o.stdout),
                format!("40 0\n42 0 {node}\n"),
                "{}",
                text(&o.stderr)
            );
        }
    }
}

#[test]
fn what_wasm32_does_not_have_is_refused_by_name() {
    let src = nodes();
    let o = yan(&["--target", "wasm32", "--backend", "cranelift"], &src);
    assert_eq!(o.status.code(), Some(2), "{}", text(&o.stderr));
    assert!(
        text(&o.stderr).contains("not supported yet: `--target wasm32`"),
        "{}",
        text(&o.stderr)
    );
    // Only a release build makes a module (17.1, R1621).
    let mut build = Command::new(common::yan());
    build.args(["build", "--target", "wasm32-freestanding", "-o"]);
    let o = build.arg(src.with_extension("wasm")).arg(&src).output();
    let o = o.unwrap();
    assert_eq!(o.status.code(), Some(2), "{}", text(&o.stderr));
    assert!(
        text(&o.stderr).contains("not supported yet: `--target wasm32-freestanding`"),
        "{}",
        text(&o.stderr)
    );
    let o = yan(&["--target", "pdp11"], &src);
    assert!(
        text(&o.stderr).contains("there are host, x86_64-unknown-linux-gnu"),
        "{}",
        text(&o.stderr)
    );
}
