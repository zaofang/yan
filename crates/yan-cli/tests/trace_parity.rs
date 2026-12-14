//! `yan run --record` writes the same trace on the interpreter and on Cranelift, the header's
//! handler bindings included (#3501 item 3).

mod common;

use std::process::Command;

/// The trace `yan run --backend BACKEND --record` writes for `src`.
fn trace(backend: &str, src: &str) -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("m.yag"), src).unwrap();
    let out = Command::new(common::yan())
        .args(["run", "--backend", backend, "--record", "t.trace", "m.yag"])
        .current_dir(dir.path())
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    std::fs::read(dir.path().join("t.trace")).unwrap()
}

fn same_on_both(src: &str, binding: &str) {
    let interp = trace("interp", src);
    assert!(
        interp
            .windows(binding.len())
            .any(|w| w == binding.as_bytes()),
        "no `{binding}` in the interpreter's trace"
    );
    assert!(interp == trace("cranelift", src), "the traces differ");
}

#[test]
fn a_made_metrics_handler_is_bound_alike() {
    same_on_both(
        "pub def main() uses io:\n    with metrics = metrics_stdout():\n        metrics.counter(\"a\", 1)\n    with metrics = discard_metrics():\n        metrics.counter(\"b\", 1)\n    io.print(\"end\")\n",
        "metrics=MetricsHandler",
    );
}

#[test]
fn the_default_metrics_handler_is_bound_alike() {
    same_on_both(
        "pub def main() uses metrics, io:\n    metrics.counter(\"a\", 1)\n    io.print(\"end\")\n",
        "metrics=live",
    );
}
