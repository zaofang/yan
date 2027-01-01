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
