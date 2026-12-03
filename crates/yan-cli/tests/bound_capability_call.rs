//! A call of a trait function with `uses` through a bound dispatches on its receiver, the first
//! value argument after the function's capabilities (R1343, #2762): on a record, an instance of a
//! generic impl, a sum, `int`, from a trait default and with a `var` receiver.

mod common;

use std::process::Command;

const PROGRAM: &str = "trait Say:
    def say(self: Self, k: int) -> int uses io: ...
    def twice(self: Self) -> int uses io:
        return self.say(1) + self.say(2)

trait Grow:
    def grow(var self: Self, by: int) uses io: ...

class W:
    n: int

class Pair[T]:
    a: T
    b: T

type Shape = Dot() | Line(len: int)

impl Say for W:
    def say(self: W, k: int) -> int uses io:
        io.print(f\"w {self.n} {k}\")
        return self.n + k

impl[T: Say] Say for Pair[T]:
    def say(self: Pair[T], k: int) -> int uses io:
        return self.a.say(k) + self.b.say(k)

impl Say for Shape:
    def say(self: Shape, k: int) -> int uses io:
        match self:
            case Dot():
                io.print(f\"dot {k}\")
            case Line(n):
                io.print(f\"line {n} {k}\")
        return k

impl Say for int:
    def say(self: int, k: int) -> int uses io:
        io.print(f\"int {self} {k}\")
        return self * k

impl Grow for W:
    def grow(var self: W, by: int) uses io:
        self.n = self.n + by
        io.print(f\"grown {self.n}\")

def greet[T: Say](x: T) -> int uses io:
    return x.say(10)

def again[T: Say](x: T) -> int uses io:
    return x.twice()

def bump[T: Grow](var x: T) uses io:
    x.grow(5)

def main() uses io:
    io.print(f\"{greet(W(n=1))}\")
    io.print(f\"{greet(Pair(a=W(n=2), b=W(n=3)))}\")
    io.print(f\"{greet(Line(len=4))}\")
    io.print(f\"{greet(7)}\")
    io.print(f\"{again(W(n=8))}\")
    w = W(n=9)
    bump(&w)
    io.print(f\"{w.n}\")
";

const OUT: &str =
    "w 1 10\n11\nw 2 10\nw 3 10\n25\nline 4 10\n10\nint 7 10\n70\nw 8 1\nw 8 2\n19\ngrown 14\n14\n";

fn run(backend: &str) -> std::process::Output {
    let dir = std::env::temp_dir().join(format!("yan-bound-capability-{backend}"));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("bound_capability_call.yag");
    std::fs::write(&file, PROGRAM).unwrap();
    Command::new(common::yan())
        .args(["run", "--backend", backend])
        .arg(&file)
        .output()
        .unwrap()
}

#[test]
fn a_capability_method_through_a_bound_agrees_on_every_backend() {
    for backend in ["interp", "machine", "cranelift"] {
        let out = run(backend);
        assert!(
            out.status.success(),
            "{backend}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), OUT, "{backend}");
    }
}
