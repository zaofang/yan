//! An executable names its build in the traces it makes as `yan run` does (7.6, R305, #2485): the
//! edition of its package and the identity hash of its `main`.

mod common;

use std::process::Command;

use common::TempDir;

#[test]
fn a_built_programs_trace_names_its_edition_and_its_root() {
    let dir = TempDir::new("yan-build-trace-header");
    std::fs::write(
        dir.join("package.yag"),
        "package: Package = Package(\n    name=\"@t/header\",\n    version=\"0.1.0\",\n    \
         yan=\"0.0.x\",\n    platform=\"cli\",\n    capabilities=[\"io\", \"rand\"],\n    \
         edition=\"2027\",\n)\n",
    )
    .unwrap();
    std::fs::create_dir(dir.join("src")).unwrap();
    let file = dir.join("src/main.yag");
    std::fs::write(
        &file,
        "def main() uses io, rand:\n    with rand = seeded(7):\n        r = record([rand])\n        \
         a = rand.next_u64()\n        h = trace(r).header\n        \
         print(f\"{h.edition} {h.roots.len()} {h.roots[0]} {a > 0}\")\n",
    )
    .unwrap();
    let yan = common::yan();
    let text = |c: &mut Command| {
        let out = c.current_dir(&*dir).output().unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).unwrap()
    };
    let run = text(Command::new(yan).arg("run").arg(&file));
    assert!(run.starts_with("2027 1 "), "{run}");
    let exe = dir.join("header");
    for level in [&[][..], &["--level", "release"]] {
        text(
            Command::new(yan)
                .arg("build")
                .args(level)
                .arg(&file)
                .arg("-o")
                .arg(&exe),
        );
        assert_eq!(text(&mut Command::new(&exe)), run, "{level:?}");
    }
}

/// A library has no `main`: its roots are its exports, whichever C calls.
#[test]
#[cfg(unix)]
fn a_trace_made_in_a_library_names_its_exports() {
    let dir = TempDir::new("yan-library-trace-header");
    let file = dir.join("lib.yag");
    std::fs::write(
        &file,
        "@export\npub def yan_roots() -> int:\n    with rand = seeded(7):\n        \
         r = record([rand])\n        a = rand.next_u64()\n        \
         n = trace(r).header.roots.len()\n        return n if a > 0 else 0\n\n\
         @export\npub def yan_same(n: int) -> int:\n    return n\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("host.c"),
        "long yan_roots(void);\nlong yan_same(long);\n\
         int main(void) { return yan_same(yan_roots()) == 2 ? 0 : 1; }\n",
    )
    .unwrap();
    let ran = |c: &mut Command| {
        let out = c.current_dir(&*dir).output().unwrap();
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{said}");
    };
    ran(Command::new(common::yan())
        .args(["build", "--emit", "staticlib", "-o", "l.a"])
        .arg(&file));
    ran(Command::new("cc").args(["host.c", "l.a", "-lpthread", "-ldl", "-lm", "-o", "host"]));
    ran(&mut Command::new(dir.join("host")));
}
