//! `io.read_all` returns the rest of standard input on every backend (#2448), and every backend
//! stops the same way on stdin it cannot read (#2522).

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

/// Stdin that is not UTF-8 stops `io.read_all` and `io.read_line` with the same tool failure on
/// every backend; native used to return an empty string or end of input instead (#2522).
#[test]
fn unreadable_stdin_stops_every_backend() {
    let dir = std::env::temp_dir().join(format!("yan-read-bad-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("all.yn"),
        "main() uses io =\n  let s = io.read_all()\n  io.print(\"read \\(s.byte_len())\")\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("line.yn"),
        "main() uses io =\n  var n = 0\n  loop\n    let l = io.read_line() else break\n    n += l.byte_len()\n  io.print(\"read \\(n)\")\n",
    )
    .unwrap();
    let input: &[u8] = b"\xff\xfe not UTF-8\n";
    for file in ["all.yn", "line.yn"] {
        for backend in ["interp", "machine", "cranelift"] {
            let mut child = Command::new(env!("CARGO_BIN_EXE_yan"))
                .args(["run", "--backend", backend, file])
                .current_dir(&dir)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child.stdin.take().unwrap().write_all(input).unwrap();
            let out = child.wait_with_output().unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(
                out.status.code(),
                Some(2),
                "{file} on {backend}: stdout {:?}, stderr {stderr:?}",
                String::from_utf8_lossy(&out.stdout)
            );
            assert!(
                out.stdout.is_empty(),
                "{file} on {backend}: printed {:?}",
                out.stdout
            );
            assert!(
                stderr.starts_with(
                    "yan: not supported yet: stdin: stream did not contain valid UTF-8"
                ),
                "{file} on {backend}: {stderr:?}"
            );
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
