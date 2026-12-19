use super::*;

fn codes(src: &str) -> Vec<String> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (_, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("elaborates");
    d.into_iter()
        .filter(|d| d.severity == yan_diag::Severity::Error)
        .map(|d| d.code)
        .collect()
}

fn zone(id: &str) -> String {
    format!("def f() -> TimeZone:\n    return TimeZone(\"{id}\")\n")
}

/// R600: a literal zone ID the bundled tzdb lacks is a compile-time error (#1209).
#[test]
fn a_literal_unknown_zone_is_e540() {
    assert_eq!(codes(&zone("Mars/Olympus")), ["E540"]);
    for id in ["Europe/Paris", "UTC", "+05:30", "America/Sao_Paulo"] {
        assert!(codes(&zone(id)).is_empty(), "{id}");
    }
    let computed = "def f(s: str) -> TimeZone:\n    return TimeZone(s)\n";
    assert!(codes(computed).is_empty());
}
