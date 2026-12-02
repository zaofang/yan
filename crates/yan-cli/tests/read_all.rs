//! `io.read_all` returns the rest of standard input on every backend (#2448).

use std::io::Write;
use std::process::{Command, Stdio};

#[test]
fn read_all_agrees_on_every_backend() {
    let dir = std::env::temp_dir().join(format!("yan-read-all-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("m.yn"),
        "main() uses io =\n  let s = io.read_all()\n  io.print(\"\\(s.byte_len())\")\n  io.print(s)\n",
    )
    .unwrap();
    let input = "first line\nsecond é\n\nlast";
    let run = |backend: &str| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_yan"))
            .args(["run", "--backend", backend, "m.yn"])
            .current_dir(&dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "{backend}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let want = format!("{}\n{input}\n", input.len());
    for backend in ["interp", "machine", "cranelift"] {
        assert_eq!(run(backend), want, "{backend}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
