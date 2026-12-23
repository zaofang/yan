//! A `match` binder of a copy type is a copy (4.2 rule 2), so passing it to a call that takes the
//! scrutinee's list `inout` is no E402; a non-copy binder is a view of the element (R1068) and
//! still is (#4161).

mod common;

use std::process::Command;

const COPY: &str = "type T = A(n: int) | B()

grow(xs: List[T]) -> List[T] =
  var out = xs.copy()
  match out[0]
    A(n: n) -> out.insert(n, B())
    B() -> ()
  out

name(t: T) -> str =
  match t
    A(n: n) -> \"A\\(n)\"
    B() -> \"B\"

main() uses io =
  for xs in [[A(n: 1), A(n: 2)], [A(n: 0)], [B(), A(n: 3)]]
    let ys = grow(xs)
    var line = \"\"
    for t in ys
      line = line + name(t) + \" \"
    io.print(line)
";

const OUT: &str = "A1 B A2 \nB A0 \nB A3 \n";

const VIEW: &str = "type T = A(s: str) | B()

put(var xs: List[T], s: str) -> () =
  xs.append(A(s: s.copy()))

grow(xs: List[T]) -> List[T] =
  var out = xs.copy()
  match out[0]
    A(s: s) -> put(&out, s)
    B() -> ()
  out
";

fn file(name: &str, src: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-match-copy-binder-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join(name);
    std::fs::write(&f, src).unwrap();
    f
}

#[test]
fn a_copy_binder_passed_beside_inout_of_its_list_checks_and_runs() {
    let f = file("copy.yn", COPY);
    let out = Command::new(common::yan())
        .arg("check")
        .arg(&f)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    for backend in ["interp", "machine", "cranelift"] {
        let out = Command::new(common::yan())
            .args(["run", "--backend", backend])
            .arg(&f)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{backend}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), OUT, "{backend}");
    }
}

#[test]
fn a_str_binder_passed_beside_inout_of_its_list_is_e402() {
    let f = file("view.yn", VIEW);
    let out = Command::new(common::yan())
        .arg("check")
        .arg(&f)
        .output()
        .unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{text}");
    let codes: Vec<&str> = (text.lines())
        .filter_map(|l| l.split_whitespace().next())
        .filter(|c| c.starts_with(['E', 'W']))
        .collect();
    assert_eq!(codes, ["E402"], "{text}");
}
