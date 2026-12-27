from tools import catalogue_check as cc


def test_range_rows_cover_codes() -> None:
    rows, ranges = cc.catalogued("| N01 to N03 | notes |\n| E100 | x |\n")
    assert rows == {"E100"} and ranges == {"N01", "N02", "N03"}


def test_code_missing_from_catalogue_fails() -> None:
    assert cc.check({"E100"}, set(), {"E100", "E101"}, set(), set()) == [
        "E101: used in crates, missing from the catalogue"
    ]


def test_catalogued_code_unused_fails() -> None:
    assert cc.check({"E100", "E101"}, set(), {"E100"}, set(), set()) == [
        "E101: in the catalogue, not used in crates, and not unimplemented in spec/code-map.toml"
    ]


def test_an_unimplemented_or_retired_code_may_be_absent() -> None:
    assert cc.check({"E100", "E101", "E102"}, set(), {"E100"}, {"E101"}, {"E102"}) == []


def test_a_retired_code_in_use_fails() -> None:
    assert cc.check({"E100"}, set(), {"E100"}, set(), {"E100"}) == [
        "E100: retired or reserved, but used in crates"
    ]


def test_test_modules_are_not_crate_source() -> None:
    src = (
        'fn a() -> &str { "E100" }\n'
        "#[cfg(test)]\n"
        "mod tests {\n"
        '    fn b() { let s = "{"; let c = \'}\'; f("E000"); }\n'
        "}\n"
        'fn c() -> &str { "E101" }\n'
    )
    kept = cc.non_test(src)
    assert '"E100"' in kept and '"E101"' in kept and '"E000"' not in kept


def test_repo_is_clean() -> None:
    assert cc.main() == 0
