//! The `pre` and `post` of a trait's method in each impl of it (8.5 rule 5, R1633, #4827).

use super::*;

/// The codes of `src` under `opts`, each at its line.
fn codes(src: &str, opts: Options) -> Vec<String> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (m, mut d) = elaborate("t.yag", src, &m.expect("parses"), opts).expect("supported");
    d.extend(yan_check::check("t.yag", src, &m));
    (d.iter().filter(|d| d.code.starts_with('E')))
        .map(|d| format!("{} {}", d.code, d.span.line))
        .collect()
}

/// A trait whose `at` states `given`, and an impl of it that states `own` and returns `n`.
fn with(given: &str, own: &str) -> String {
    let lines = |t: &str| {
        (t.split(';').filter(|l| !l.is_empty()))
            .map(|l| format!("        {l}\n"))
            .collect::<String>()
    };
    format!(
        "class A:\n    k: int\n\ntrait At:\n    def at(self: Self, n: int, top: int) -> int:\n{}        \
         ...\n\nimpl At for A:\n    def at(self: Self, n: int, top: int) -> int:\n{}        \
         return n\n",
        lines(given),
        lines(own)
    )
}

#[test]
fn an_impl_may_ask_for_what_the_trait_implies_and_no_more() {
    for (given, own) in [
        ("pre n > 0", "pre n >= 0"),
        ("pre n > 0", "pre n > 0"),
        ("pre 0 <= n;pre n < top", "pre top > 0"),
        ("pre 0 <= n and n < top", "pre n <= top;pre n > -3"),
        ("pre n % 2 == 1", "pre n % 2 == 1"),
        ("", "pre True"),
        ("pre n > 0", "pre n > 0 or top > 0"),
    ] {
        assert!(
            codes(&with(given, own), Options::default()).is_empty(),
            "{given} | {own}"
        );
    }
    for (given, own, line) in [
        ("", "pre n > 0", 10),
        ("pre n >= 0", "pre n > 0", 11),
        ("pre n > 0", "pre n >= 0;pre n < top", 12),
        ("pre n > 0 or top > 0", "pre n > 0", 11),
    ] {
        let got = codes(&with(given, own), Options::default());
        assert_eq!(got, [format!("E622 {line}")], "{given} | {own}");
    }
}

#[test]
fn the_hole_below_a_stated_contract_is_no_missing_body() {
    let release = Options {
        release: true,
        ..Options::default()
    };
    assert!(codes(&with("pre n > 0;post out > 0", ""), release).is_empty());
}

#[test]
fn a_proof_of_an_impl_has_the_goals_and_the_facts_of_its_trait() {
    let prove = || Options {
        prove: true,
        ..Options::default()
    };
    let at = |given: &str, own: &str| {
        let src = format!("@@prove\n\n{}", with(given, own));
        codes(&src, prove())
    };
    assert!(at("pre n > 0;post out > 0", "").is_empty());
    assert_eq!(at("pre n > 0;post out > 1", ""), ["E603 14"]);
    // Beside a `pre` of its own, the trait's `post` is owed where the trait's `pre` held.
    assert!(at("pre n > 0;post out > 0", "pre n >= 0").is_empty());
    assert_eq!(at("pre n > 0;post out > 1", "pre n >= 0"), ["E603 15"]);
    assert_eq!(
        at("pre n > 0;post out > 0", "pre n >= 0;post out > 0"),
        ["E603 16"]
    );
}
