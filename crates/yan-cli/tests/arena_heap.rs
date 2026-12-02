//! Values with heap blocks in an arena slot (R1002), a `Lazy` and a `Once` (R393): each read
//! is the value, each `set` drops the old one, and dropping the arena or cell drops what it
//! holds. The interpreter, the machine and native code agree and free what they allocated.

mod common;

use std::process::{Command, Output};

const REF: &str = "main() uses io =\n  let arena = Arena()\n  let a = \"ab\"\n  let r = arena.alloc(a + \"cd\")\n  io.print(r.get())\n  r.set(a + \"ef\")\n  io.print(r.get())\n  let xs = arena.alloc([1, 2, 3])\n  xs.set([4, 5])\n  io.print(\"\\(xs.get().len())\")\n  let n = arena.alloc(7)\n  io.print(\"\\(n.get())\")\n";

const REF_OUT: &str = "abcd\nabef\n2\n7\n";

const RECORD: &str = "type P = { name: Str, tags: List[Str] }\n\nmain() uses io =\n  let arena = Arena()\n  let a = \"x\"\n  let p = arena.alloc(P(name: a + \"1\", tags: [a + \"2\", a + \"3\"]))\n  io.print(p.get().name)\n  p.set(P(name: a + \"4\", tags: []))\n  io.print(\"\\(p.get().tags.len())\")\n  let q = arena.alloc(Some(a + \"5\"))\n  match q.get()\n    Some(s) -> io.print(s)\n    None -> io.print(\"none\")\n";

const RECORD_OUT: &str = "x1\n0\nx5\n";

const CELLS: &str = "def main() uses io:\n    a = \"ab\"\n    l = Lazy[str](lambda: a + \"cd\")\n    print(l.force())\n    print(l.force())\n    u = Lazy[str](lambda: a + \"never\")\n    o = Once[list[str]]()\n    print(len(o.get_or_init(lambda: [a + \"1\", a + \"2\"])))\n    print(len(o.get_or_init(lambda: [a + \"3\"])))\n    match o.get():\n        case Some(xs):\n            print(xs[0])\n        case None:\n            print(\"none\")\n";

const CELLS_OUT: &str = "abcd\nabcd\n2\n2\nab1\n";

fn run(name: &str, file: &str, backend: &str, src: &str, flags: &[&str]) -> Output {
    let dir = std::env::temp_dir().join(format!("yan-arena-heap-{name}-{backend}"));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(file);
    std::fs::write(&file, src).unwrap();
    Command::new(common::yan())
        .args(["run", "--backend", backend])
        .args(flags)
        .arg(&file)
        .output()
        .unwrap()
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

const CASES: [(&str, &str, &str, &str); 3] = [
    ("ref", "r.yn", REF, REF_OUT),
    ("record", "b.yn", RECORD, RECORD_OUT),
    ("cells", "c.yag", CELLS, CELLS_OUT),
];

#[test]
fn every_backend_agrees_and_frees_what_it_allocated() {
    for (name, file, src, want) in CASES {
        for b in ["interp", "machine", "cranelift"] {
            let out = run(name, file, b, src, &["--report-live"]);
            assert!(out.status.success(), "{name} {b}: {}", text(&out.stderr));
            assert_eq!(text(&out.stdout), want, "{name} {b}");
            if b == "cranelift" {
                assert!(
                    text(&out.stderr).contains("live: 0"),
                    "{name}: {}",
                    text(&out.stderr)
                );
            }
        }
    }
}

#[test]
fn the_machine_sees_no_double_drop_or_leak() {
    for (name, file, src, want) in CASES {
        let out = run(name, file, "machine", src, &["--ub=deny-leaks"]);
        assert!(out.status.success(), "{name}: {}", text(&out.stderr));
        assert_eq!(text(&out.stdout), want, "{name}");
    }
}
