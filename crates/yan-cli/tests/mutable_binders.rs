//! A name a `case` pattern or a `for` target binds takes the mutability R214 infers for a local:
//! it is mutable when its scope assigns it, assigns through it, lends it as `&x` or calls a `var`
//! receiver method on it, so assigning it is no E403 (#4514). Yan Core binds a pattern's names
//! immutably, so elaboration binds such a binder under a generated name and rebinds it `var` at
//! the head of the arm, which `yan view` prints back as the binder. Yan declares mutability
//! (15.3), so there a binder stays immutable.

mod common;

use std::path::PathBuf;
use std::process::{Command, Output};

const SRC: &str = "type State = Ready() | Idle()

def bump(var k: int) -> bool:
    k += 1
    return k > 5

def h(o: int | None) -> int:
    match o:
        case Some(rd):
            rd = 6
            return rd
        case None:
            return 0

def guarded(o: int | None) -> int:
    match o:
        case Some(n) if bump(&n):
            return n
        case Some(n):
            n += 10
            return n
        case None:
            return 0

def whole(o: tuple[int, int]) -> int:
    match o:
        case (x, y) as w:
            x += y
            w = (x, x)
            return w[0] + w[1]

def grow(o: list[int] | None) -> int:
    match o:
        case Some(xs):
            xs.append(3)
            return xs.len()
        case None:
            return 0

def element(xss: list[list[int] | None]) -> int:
    for o in xss:
        match o:
            case Some(xs):
                xs.append(3)
                return xs.len() * 10 + xss.len()
            case None:
                pass
    return 0

def doubled(xs: list[int]) -> int:
    t = 0
    for x in xs:
        x = x * 2
        t += x
    return t

def pairs(ps: list[tuple[int, int]]) -> int:
    t = 0
    for a, b in ps:
        a = a + b
        t += a
    return t

pub def main() uses io:
    io.print(f\"{h(1)} {h(None)} {guarded(5)} {guarded(1)} {guarded(None)} {whole((1, 2))}\")
    io.print(f\"{grow([1])} {element([None, [1]])} {doubled([1, 2])} {pairs([(1, 2), (3, 4)])}\")
";

const OUT: &str = "6 0 6 11 0 6\n2 22 6 10\n";

/// #3491's first program: a case binder spelled like a variant, assigned in a loop under the
/// narrowing of the outer local of its name, which it leaves in place.
const LOOP: &str = "type State = Ready() | Idle()

def f(o: int | None, q: int | None) -> int:
    Ready = o
    if Ready is not None:
        for i in range(2):
            match q:
                case Some(Ready):
                    Ready = 6
                case None:
                    pass
        return Ready
    return 0

pub def main() uses io:
    io.print(f\"{f(1, 2)} {f(1, None)} {f(None, 2)}\")
";

/// Yan declares mutability: a case binder and a `for` target are immutable there.
const YN: &str = "h(o: Option[int]) -> int =
  match o
    Some(x) ->
      x = 6
      x
    None -> 0

g(xs: List[int]) -> int =
  var t = 0
  for x in xs
    x = x * 2
    t += x
  t
";

fn file(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-mutable-binders-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join(name);
    std::fs::write(&f, src).unwrap();
    f
}

fn yan(args: &[&str], f: &PathBuf) -> Output {
    Command::new(common::yan())
        .args(args)
        .arg(f)
        .output()
        .unwrap()
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

#[test]
fn an_assigned_binder_checks_and_runs_on_every_backend() {
    let f = file("binders.yag", SRC);
    let out = yan(&["check", "--strict"], &f);
    assert!(
        out.status.success() && out.stdout.is_empty(),
        "{}{}",
        text(&out.stdout),
        text(&out.stderr)
    );
    for backend in ["interp", "machine", "cranelift"] {
        let out = yan(&["run", "--backend", backend], &f);
        assert!(out.status.success(), "{backend}: {}", text(&out.stderr));
        assert_eq!(text(&out.stdout), OUT, "{backend}");
    }
}

#[test]
fn a_binder_assigned_in_a_loop_keeps_the_outer_narrowing() {
    let f = file("loop.yag", LOOP);
    let out = yan(&["check", "--strict"], &f);
    assert!(
        out.status.success() && out.stdout.is_empty(),
        "{}{}",
        text(&out.stdout),
        text(&out.stderr)
    );
    for backend in ["interp", "machine", "cranelift"] {
        let out = yan(&["run", "--backend", backend], &f);
        assert!(out.status.success(), "{backend}: {}", text(&out.stderr));
        assert_eq!(text(&out.stdout), "1 1 0\n", "{backend}");
    }
}

#[test]
fn view_prints_a_mutable_binder_back_as_written() {
    let f = file("view.yag", SRC);
    let out = yan(&["view", "--as", "yag", "--strict"], &f);
    assert!(out.status.success(), "{}", text(&out.stderr));
    assert_eq!(text(&out.stdout), SRC);
    let out = yan(&["view", "--as", "yir"], &f);
    assert!(out.status.success(), "{}", text(&out.stderr));
    let core = text(&out.stdout);
    assert!(core.contains("Some { value: _b"), "{core}");
    assert!(core.contains("var rd: i64 = _b"), "{core}");
    assert!(core.contains("var x: i64 = xs[_i"), "{core}");
}

#[test]
fn a_yan_binder_stays_immutable() {
    let f = file("binders.yn", YN);
    let out = yan(&["check"], &f);
    assert!(!out.status.success());
    let d = text(&out.stdout);
    assert_eq!(d.matches("E403").count(), 2, "{d}");
}
