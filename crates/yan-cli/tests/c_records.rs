//! `@layout(c)` records cross to and from C by value as the C compiler passes them (12.5, RFC 0083
//! D8, #1524 item 6), and so do more scalars than there are registers and the further arguments of
//! a variadic (12.3, #1215): a C program and a Yan one call the same generated functions with the same
//! arguments, and print the same results.
#![cfg(target_os = "linux")]

mod common;

use std::fmt::Write;
use std::process::Command;

/// The scalars that C's default argument promotions keep, but for the pointer.
const KEPT: [usize; 5] = [5, 6, 7, 8, 9];

/// The scalars of a field or a parameter, in Yan and in C. The pointer is last.
const SCALARS: [(&str, &str); 11] = [
    ("bool", "_Bool"),
    ("i8", "int8_t"),
    ("u8", "uint8_t"),
    ("i16", "int16_t"),
    ("u16", "uint16_t"),
    ("i32", "int32_t"),
    ("u32", "uint32_t"),
    ("i64", "int64_t"),
    ("u64", "uint64_t"),
    ("f64", "double"),
    ("Ptr[u8]", "uint8_t *"),
];

/// A fixed sequence, so a failure names the same function in every run.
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

#[derive(Clone, Copy)]
enum Ty {
    Scalar(usize),
    Record(usize),
}

struct Gen {
    d: Draw,
    /// How many of `SCALARS` occur.
    scalars: usize,
    records: Vec<Vec<Ty>>,
}

impl Gen {
    fn scalar(&mut self) -> Ty {
        // Half are `f64`s, whose registers are their own.
        match self.d.below(2) {
            0 => Ty::Scalar(9),
            _ => Ty::Scalar(self.d.below(self.scalars)),
        }
    }

    fn names(t: Ty) -> (String, String) {
        match t {
            Ty::Scalar(s) => (SCALARS[s].0.into(), SCALARS[s].1.into()),
            Ty::Record(r) => (format!("R{r}"), format!("struct R{r}")),
        }
    }

    /// A value of `t`, in Yan and in C.
    fn value(&mut self, t: Ty) -> (String, String) {
        let n = self.d.below(100);
        match t {
            Ty::Scalar(0) => match n % 2 {
                0 => ("False".into(), "0".into()),
                _ => ("True".into(), "1".into()),
            },
            Ty::Scalar(s @ (1 | 3 | 5 | 7)) if n.is_multiple_of(2) => {
                (format!("-{n}"), format!("({})-{n}", SCALARS[s].1))
            }
            Ty::Scalar(9) => (format!("{n}.5"), format!("{n}.5")),
            Ty::Scalar(10) => (
                format!("ptr.without_provenance[u8]({n})"),
                format!("(uint8_t *){n}"),
            ),
            Ty::Scalar(_) => (n.to_string(), n.to_string()),
            Ty::Record(r) => {
                let fields = self.records[r].clone();
                let vs: Vec<_> = fields.into_iter().map(|t| self.value(t)).collect();
                let yan = vs.iter().enumerate().map(|(i, v)| format!("f{i}: {}", v.0));
                let c: Vec<_> = vs.iter().map(|v| v.1.clone()).collect();
                (
                    format!("R{r}({})", yan.collect::<Vec<_>>().join(", ")),
                    format!("(struct R{r}){{ {} }}", c.join(", ")),
                )
            }
        }
    }

    /// The scalars below `at`, a place of type `t`.
    fn leaves(&self, t: Ty, at: &str, out: &mut Vec<(usize, String)>) {
        match t {
            Ty::Scalar(s) => out.push((s, at.to_owned())),
            Ty::Record(r) => {
                for (i, f) in self.records[r].iter().enumerate() {
                    self.leaves(*f, &format!("{at}.f{i}"), out);
                }
            }
        }
    }
}

/// Yan's and C's programs, and the C library they call.
fn programs(seed: u64, scalars: usize) -> [String; 3] {
    let records = Vec::new();
    let mut g = Gen {
        d: Draw(seed),
        scalars,
        records,
    };
    let (mut yan, mut lib) = (
        String::new(),
        String::from("#include <stdarg.h>\n#include <stdint.h>\n"),
    );
    for r in 0..16 {
        let field = |g: &mut Gen| match g.d.below(5) {
            0 if r > 0 => Ty::Record(g.d.below(r.min(6))),
            _ => g.scalar(),
        };
        let fields: Vec<_> = (0..1 + g.d.below(4)).map(|_| field(&mut g)).collect();
        let named = fields.iter().map(|t| Gen::names(*t)).enumerate();
        let (y, c): (Vec<_>, Vec<_>) = named
            .map(|(i, (y, c))| (format!("f{i}: {y}"), format!("{c} f{i};")))
            .unzip();
        let packed = r % 8 == 7;
        let (attr, c_attr) = match packed {
            true => ("c, packed(1)", " __attribute__((packed))"),
            false => ("c", ""),
        };
        writeln!(yan, "@layout({attr})\ntype R{r} = {{ {} }}\n", y.join(", ")).unwrap();
        writeln!(lib, "struct{c_attr} R{r} {{ {} }};", c.join(" ")).unwrap();
        g.records.push(fields);
    }
    lib.push_str("static uint64_t h;\nuint64_t mixed(void) { return h; }\n");
    yan.push_str("unsafe extern \"C\" lib c link \"yanrecords\"\n  safe mixed() -> u64\n");
    let typed = KEPT.iter().filter(|s| **s < 9);
    let typed = typed.map(|s| format!("\nt{s}(x: {0}) -> {0} = x\n", SCALARS[*s].0));
    let mut main = typed.collect::<String>() + "\nmain() uses io, c =\n";
    let mut c_main = String::from("int main(void) {\n");
    for f in 0..48 {
        let ty = |g: &mut Gen| match g.d.below(3) {
            0 => g.scalar(),
            _ => Ty::Record(g.d.below(16)),
        };
        // One in four takes many scalars, and one in four is variadic.
        let (many, variadic) = (f % 4 == 3, f % 4 == 1);
        let declared = 1 + g.d.below(if many { 20 } else { 6 });
        let mut params: Vec<_> = (0..declared)
            .map(|_| if many { g.scalar() } else { ty(&mut g) })
            .collect();
        if variadic {
            for _ in 0..g.d.below(16) {
                let k = g.d.below(KEPT.len() + scalars - 10);
                params.push(Ty::Scalar(KEPT.get(k).copied().unwrap_or(10)));
            }
        }
        let ret = ty(&mut g);
        let (mut sig, mut c_sig, mut args, mut c_args) = (vec![], vec![], vec![], vec![]);
        let mut body = String::from("    h = 7;\n");
        if variadic {
            writeln!(
                body,
                "    va_list more;\n    va_start(more, p{});",
                declared - 1
            )
            .unwrap();
        }
        for (i, p) in params.iter().enumerate() {
            let (y, c) = Gen::names(*p);
            let value = g.value(*p);
            if i < declared {
                sig.push(format!("p{i}: {y}"));
                c_sig.push(format!("{c} p{i}"));
                args.push(value.0);
                c_args.push(value.1);
            } else {
                writeln!(body, "    {c} p{i} = va_arg(more, {c});").unwrap();
                args.push(match p {
                    Ty::Scalar(s @ 0..9) => format!("t{s}({})", value.0),
                    _ => value.0,
                });
                c_args.push(format!("({c})({})", value.1));
            }
            let mut leaves = Vec::new();
            g.leaves(*p, &format!("p{i}"), &mut leaves);
            for (s, l) in leaves {
                let twice = if s == 9 { "2 * " } else { "" };
                writeln!(body, "    h = h * 31 + (uint64_t)(int64_t)({twice}{l});").unwrap();
            }
        }
        if variadic {
            sig.push("...".into());
            c_sig.push("...".into());
            body.push_str("    va_end(more);\n");
        }
        let (yret, cret) = Gen::names(ret);
        let mut leaves = Vec::new();
        g.leaves(ret, "r", &mut leaves);
        writeln!(body, "    {cret} r;").unwrap();
        for (i, (s, l)) in leaves.iter().enumerate() {
            let v = match s {
                0 => format!("(h >> {i}) & 1"),
                9 => format!("(double)(h % {}) + 0.5", 97 + i),
                10 => format!("(uint8_t *)(h % {})", 97 + i),
                s => format!("({})(h >> {i})", SCALARS[*s].1),
            };
            writeln!(body, "    {l} = {v};").unwrap();
        }
        writeln!(yan, "  safe f{f}({}) -> {yret}", sig.join(", ")).unwrap();
        writeln!(
            lib,
            "{cret} f{f}({}) {{\n{body}    return r;\n}}",
            c_sig.join(", ")
        )
        .unwrap();
        writeln!(main, "  let r{f} = f{f}({})", args.join(", ")).unwrap();
        writeln!(c_main, "    {cret} r{f} = f{f}({});", c_args.join(", ")).unwrap();
        let (mut show, mut c_show, mut c_vals) = (String::new(), String::new(), String::new());
        for (s, l) in leaves {
            let l = l.replacen('r', &format!("r{f}"), 1);
            let (y, fmt, c) = match s {
                0 => (l.clone(), "%s", format!("{l} ? \"True\" : \"False\"")),
                9 => (l.clone(), "%.1f", l),
                10 => (format!("{l}.addr()"), "%zu", format!("(size_t){l}")),
                8 => (l.clone(), "%lu", format!("(unsigned long){l}")),
                _ => (l.clone(), "%ld", format!("(long){l}")),
            };
            write!(show, " \\({y})").unwrap();
            write!(c_show, " {fmt}").unwrap();
            write!(c_vals, ", {c}").unwrap();
        }
        writeln!(main, "  io.print(\"f{f} \\(mixed()){show}\")").unwrap();
        writeln!(
            c_main,
            "    printf(\"f{f} %lu{c_show}\\n\", (unsigned long)mixed(){c_vals});"
        )
        .unwrap();
    }
    c_main.push_str("}\n");
    [
        format!("{yan}{main}"),
        format!("#include <stdio.h>\n#include \"lib.c\"\n{c_main}"),
        lib,
    ]
}

/// Runs both programs. Without a pointer the interpreter makes the calls, and with one its machine.
fn agree(seed: u64, scalars: usize) {
    let dir = tempfile::tempdir().unwrap();
    let at = |f: &str| dir.path().join(f);
    std::fs::create_dir(at("ffi")).unwrap();
    let [yan, c, lib] = programs(seed, scalars);
    assert!(lib.contains("va_arg(more, double)") && lib.contains(" p16)"));
    std::fs::write(at("ffi/records.yn"), yan).unwrap();
    std::fs::write(at("lib.c"), lib).unwrap();
    std::fs::write(at("main.c"), c).unwrap();
    let build = |args: &[&str]| {
        let s = Command::new("cc")
            .args(args)
            .current_dir(dir.path())
            .status();
        assert!(s.unwrap().success());
    };
    build(&["-O1", "-shared", "-fPIC", "-o", "libyanrecords.so", "lib.c"]);
    build(&["-O1", "-o", "want", "main.c"]);
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    let want = text(&Command::new(at("want")).output().unwrap().stdout);
    assert_eq!(want.lines().count(), 48);
    for backend in ["interp", "cranelift"] {
        let got = Command::new(common::yan())
            .args(["run", "--backend", backend])
            .arg(at("ffi/records.yn"))
            .env("LD_LIBRARY_PATH", dir.path())
            .output()
            .unwrap();
        assert_eq!(text(&got.stdout), want, "{backend}: {}", text(&got.stderr));
    }
}

#[test]
fn records_of_numbers_cross_as_c_passes_them() {
    for seed in 0..3 {
        agree(20_261_230 + seed, 10);
    }
}

#[test]
fn records_with_pointers_cross_as_c_passes_them() {
    for seed in 0..3 {
        agree(20_261_240 + seed, 11);
    }
}
