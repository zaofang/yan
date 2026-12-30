//! The size, alignment and field offsets that `core.mem` gives a `@layout(c)` record are the C
//! compiler's (5.2, RFC 0083 D8, #1524 item 4): one program in each language prints them for the
//! same generated records.
#![cfg(unix)]

mod common;

use std::fmt::Write;
use std::process::Command;

/// The scalars that cross, in Yan and in C.
const SCALARS: [(&str, &str); 13] = [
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

#[test]
fn a_c_record_lies_as_the_c_compiler_lays_it_out() {
    let (mut yan, mut c) = (
        String::new(),
        String::from("#include <stddef.h>\n#include <stdint.h>\n#include <stdio.h>\n"),
    );
    let (mut yan_main, mut c_main) = (
        String::from("\nmain() uses io =\n"),
        String::from("int main(void) {\n"),
    );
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
            write!(offs, ", offsetof(struct R{r}, f{f})").unwrap();
        }
        let n = fields.len();
        writeln!(
            yan,
            "@layout({attr})\ntype R{r} = {{ {} }}\n",
            fields.join(", ")
        )
        .unwrap();
        writeln!(
            yan_main,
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
        writeln!(
            c_main,
            "    printf(\"R{r} %zu %zu{}\\n\", sizeof(struct R{r}), _Alignof(struct R{r}){offs});",
            " %zu".repeat(n)
        )
        .unwrap();
    }
    c_main.push_str("}\n");
    let dir = tempfile::tempdir().unwrap();
    let ffi = dir.path().join("ffi");
    std::fs::create_dir(&ffi).unwrap();
    let (src, csrc, exe) = (
        ffi.join("layouts.yn"),
        dir.path().join("layouts.c"),
        dir.path().join("layouts"),
    );
    std::fs::write(&src, format!("{yan}{yan_main}")).unwrap();
    std::fs::write(&csrc, format!("{c}{c_main}")).unwrap();
    let built = Command::new("cc")
        .arg("-o")
        .args([&exe, &csrc])
        .status()
        .unwrap();
    assert!(built.success());
    let want = Command::new(&exe).output().unwrap();
    let got = Command::new(common::yan())
        .arg("run")
        .arg(&src)
        .output()
        .unwrap();
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    assert_eq!(
        text(&got.stdout),
        text(&want.stdout),
        "{}",
        text(&got.stderr)
    );
}
