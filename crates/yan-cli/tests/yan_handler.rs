//! A capability handler written in Yan and bound with `with` serves the operations in its scope,
//! callees included (7.3, R672, #3686); outside the `with` the host handler serves them again.
//! Native code refuses such a binding with E017 until it dispatches on it (#3686).

mod common;

use std::process::Command;

const PROGRAM: &str = "class Quiet:
    n: int

impl Metrics for Quiet:
    def counter(self: Self, name: str, delta: int) -> None:
        assert (name == \"hits\" and delta == 1) or (name == \"deep\" and delta == 2)
    def gauge(self: Self, name: str, value: float) -> None:
        assert name == \"load\" and value == 0.5
    def histogram(self: Self, name: str, value: float) -> None:
        assert False

def tick() uses metrics:
    metrics.counter(\"deep\", 2)
    metrics.gauge(\"load\", 0.5)

pub def main() uses io, metrics:
    with metrics = Quiet(n=0):
        metrics.counter(\"hits\", 1)
        tick()
    metrics.counter(\"after\", 3)
    io.print(\"done\")
";

fn run(backend: &str, name: &str, src: &str) -> std::process::Output {
    let dir = std::env::temp_dir().join(format!("yan-handler-{backend}"));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(name);
    std::fs::write(&file, src).unwrap();
    Command::new(common::yan())
        .args(["run", "--backend", backend])
        .arg(&file)
        .output()
        .unwrap()
}

#[test]
fn a_yan_handler_serves_the_operations_in_its_with() {
    let out = run("interp", "quiet.yag", PROGRAM);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{err}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "done\n");
    assert_eq!(err, "metric=counter name=after value=3\n");
}

#[test]
fn a_yan_handler_method_runs_rather_than_the_host_sink() {
    let src = PROGRAM.replace("delta == 1", "delta == 9");
    let out = run("interp", "loud.yag", &src);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{err}");
    assert!(err.contains("at Quiet.counter"), "{err}");
    assert!(!err.contains("metric="), "{err}");
}

#[test]
fn native_code_refuses_a_yan_handler_binding() {
    for backend in ["machine", "cranelift"] {
        let out = run(backend, "quiet.yag", PROGRAM);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{backend}: {err}");
        assert!(err.contains("E017"), "{backend}: {err}");
    }
}
