//! A call's span is its callee's on both surfaces (#2775 item 3, #3414), so a fix on the call's
//! name replaces the name alone, and a fix that wraps or follows the call covers it through its
//! closing parenthesis. Each fix verifies (R292) in `.yn` as in `.yag`.

mod common;

use std::process::Command;

/// The JSON records `yan check` gives for `src` written to `file`.
fn check(name: &str, file: &str, src: &str) -> Vec<serde_json::Value> {
    let dir = std::env::temp_dir().join(format!("yan-call-span-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(file), src).unwrap();
    let out = Command::new(common::yan())
        .args(["check", "--format", "json", file])
        .current_dir(&dir)
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(&text).unwrap_or_else(|e| panic!("{e}: {text}"))
}

/// The one `code` record's verified fixes, as (line, col, text) of their first edit.
fn fixes(ds: &[serde_json::Value], code: &str) -> Vec<(u64, u64, String)> {
    let d: Vec<_> = ds.iter().filter(|d| d["code"] == code).collect();
    assert_eq!(d.len(), 1, "{ds:?}");
    (d[0]["fixes"].as_array().into_iter().flatten())
        .filter(|f| f["verified"] == true)
        .map(|f| {
            let e = &f["edits"][0];
            (
                e["span"]["line"].as_u64().unwrap(),
                e["span"]["col"].as_u64().unwrap(),
                e["text"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

/// Each case: name, `.yn` source, `.yag` source, code, and the fix's (line, col, text) in each.
type Case = (
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    (u64, u64, &'static str),
    (u64, u64, &'static str),
);

const CASES: &[Case] = &[
    // The near name replaces the callee and keeps the arguments.
    (
        "near-name",
        "double(n: int) -> int =\n  return doubel(n) + 1\n",
        "def double(n: int) -> int:\n    return doubel(n) + 1\n",
        "E200",
        (2, 10, "double"),
        (2, 12, "double"),
    ),
    // `?` follows the whole call.
    (
        "propagate",
        "type E = { msg: str }\n\nparse(s: str) -> int fail E = s.parse_int() else fail E(msg: copy s)\n\nf(s: str) -> int fail E =\n  let n = parse(s)\n  n\n",
        "class E:\n    msg: str\n\ndef parse(s: str) -> int fail E:\n    return s.parse_int() else fail E(msg=s.copy())\n\ndef f(s: str) -> int fail E:\n    n = parse(s)\n    return n\n",
        "E315",
        (6, 11, "parse(s)?"),
        (8, 9, "parse(s)?"),
    ),
    // `widen(...)` wraps the whole call.
    (
        "widen",
        "type Pos = newtype[int]\n\nps() -> List[Pos] = [Pos(1)]\n\nh() -> List[int] = ps()\n",
        "type Pos = newtype[int]\n\ndef ps() -> list[Pos]:\n    return [Pos(1)]\n\ndef h() -> list[int]:\n    return ps()\n",
        "E201",
        (5, 20, "widen(ps())"),
        (7, 12, "widen(ps())"),
    ),
    // `Some(...)` wraps the whole call.
    (
        "some",
        "type MaybeInt = int | ()\n\ng(n: int) -> int = n\n\nf(n: int) -> MaybeInt? = g(n)\n",
        "type MaybeInt = int | None\n\ndef g(n: int) -> int:\n    return n\n\ndef f(n: int) -> MaybeInt | None:\n    return g(n)\n",
        "E201",
        (5, 26, "Some(g(n))"),
        (7, 12, "Some(g(n))"),
    ),
    // The default wraps a call with no argument through its parenthesis.
    (
        "unwrap",
        "g() -> int? = 1\n\nf() -> int = g() + 1\n",
        "def g() -> int | None:\n    return 1\n\ndef f() -> int:\n    return g() + 1\n",
        "E201",
        (3, 14, "(g() else 0)"),
        (5, 12, "(g() else 0)"),
    ),
];

#[test]
fn fixes_on_a_call_cover_its_name_or_the_whole_call_on_both_surfaces() {
    for (name, yn, yag, code, at_yn, at_yag) in CASES {
        for (file, src, (line, col, text)) in [("m.yn", yn, at_yn), ("m.yag", yag, at_yag)] {
            let ds = check(&format!("{name}-{file}"), file, src);
            assert_eq!(
                fixes(&ds, code),
                [(*line, *col, (*text).to_owned())],
                "{name} {file}: {ds:?}"
            );
        }
    }
}

/// A `.yn` diagnostic on a call is at its callee, as in `.yag`: the same line and column as
/// before, ending where the name ends.
#[test]
fn a_yn_calls_diagnostic_covers_its_callee() {
    let ds = check(
        "span",
        "m.yn",
        "double(n: int) -> int =\n  return doubel(n) + 1\n",
    );
    let d = ds.iter().find(|d| d["code"] == "E200").expect("an E200");
    let s = &d["span"];
    assert_eq!(
        (&s["line"], &s["col"], &s["end_line"], &s["end_col"]),
        (&2.into(), &10.into(), &2.into(), &16.into()),
        "{d}"
    );
    assert_eq!(d["quote"], "doubel", "{d}");
}
