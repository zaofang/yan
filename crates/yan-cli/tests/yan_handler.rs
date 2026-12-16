//! A capability handler written in Yan and bound with `with` serves the operations in its scope,
//! callees included (7.3, R672, #3686); outside the `with` the host handler serves them again.
//! The interpreter and native code agree.

mod common;

use std::process::Command;

const BACKENDS: [&str; 3] = ["interp", "machine", "cranelift"];

// `tag` is a block the handler owns: each call borrows it and the end of the `with` drops it.
const PROGRAM: &str = "class Quiet:
    tag: str

impl Metrics for Quiet:
    def counter(self: Self, name: str, delta: int) -> None:
        assert self.tag == \"q\"
        assert (name == \"hits\" and delta == 1) or (name == \"deep\" and delta == 2)
    def gauge(self: Self, name: str, value: float) -> None:
        assert name == \"load\" and value == 0.5
    def histogram(self: Self, name: str, value: float) -> None:
        assert False

def tick() uses metrics:
    metrics.counter(\"deep\", 2)
    metrics.gauge(\"load\", 0.5)

pub def main() uses io, metrics:
    with metrics = Quiet(tag=\"q\"):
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
    for backend in BACKENDS {
        let out = run(backend, "quiet.yag", PROGRAM);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{backend}: {err}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "done\n", "{backend}");
        assert_eq!(err, "metric=counter name=after value=3\n", "{backend}");
    }
}

#[test]
fn a_yan_handler_method_runs_rather_than_the_host_sink() {
    let src = PROGRAM.replace("delta == 1", "delta == 9");
    for backend in BACKENDS {
        let out = run(backend, "loud.yag", &src);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{backend}: {err}");
        assert!(err.contains("panic(assert)"), "{backend}: {err}");
        assert!(!err.contains("metric="), "{backend}: {err}");
    }
}

// A replay handler's word (`REPLAY_BASE` plus a table index) is not a Yan handler's, though the
// program has a Yan implementation of the operation it replays. The machine backend has no
// recorder yet.
#[test]
fn a_replay_handler_beside_a_yan_handler_replays() {
    let src = "class Named:
    tag: str

impl Fault for Named:
    def maybe(self: Self, name: str) -> bool:
        return self.tag == name

pub def main() uses io, fault:
    with fault = Named(tag=\"n\"):
        a = fault.maybe(\"disk\")
    with fault = sim(3):
        s = record([fault])
        b = fault.maybe(\"disk\")
        t = trace(s)
        with fault = replay(t):
            c = fault.maybe(\"disk\")
        io.print(f\"{a} {b} {c}\")
";
    for backend in ["interp", "cranelift"] {
        let out = run(backend, "replay.yag", src);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{backend}: {err}");
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "False True True\n",
            "{backend}"
        );
    }
}
