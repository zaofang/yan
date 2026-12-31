//! C calls over the program's own memory give the same result on the interpreter's side, where the
//! abstract machine makes them, as in native code (RFC 0237).

mod common;

use std::path::Path;
use std::process::Command;

#[test]
fn c_reads_and_writes_the_programs_memory_alike_on_both_backends() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/c_memory/ffi");
    for name in ["vec", "tm", "keep", "bytes", "views", "view_pointer"] {
        let file = dir.join(name).with_extension("yn");
        let src = std::fs::read_to_string(&file).unwrap();
        let want: String = (src.lines().skip_while(|l| *l != "-- stdout:").skip(1))
            .map_while(|l| l.strip_prefix("-- "))
            .flat_map(|l| [l, "\n"])
            .collect();
        for backend in ["interp", "cranelift"] {
            let out = Command::new(common::yan())
                .args(["run", "--backend", backend])
                .arg(&file)
                .output()
                .unwrap();
            let err = String::from_utf8_lossy(&out.stderr);
            assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{name}: {err}");
        }
    }
}
