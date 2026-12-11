from tools.rows import (
    allocations,
    case_with_row_errors,
    check,
    code_map_errors,
    expand,
    missing_sections,
    next_code,
    renumbering,
)


def test_expand_lists_and_ranges() -> None:
    assert expand("R1, R2") == ["R1", "R2"]
    assert expand("R450 to R452; SQ30 to SQ31") == ["R450", "R451", "R452", "SQ30", "SQ31"]


def test_row_allocated_twice_is_an_error() -> None:
    _, errors = allocations([{"rows": "R1 to R3"}, {"rows": "R3"}])
    assert errors == ["R3 allocated by entries 0 and 1 (R3)"]


def test_also_maps_without_allocating() -> None:
    assert allocations([{"rows": "R1"}, {"rows": "R1, R2", "also": ["R1"]}])[1] == []
    assert allocations([{"rows": "R2", "also": ["R9"]}])[1] == [
        "entry 0 (R2) lists R9 in also, but no entry allocates it"
    ]


def test_repository_registry_is_consistent() -> None:
    assert check() == []


def test_next_code_follows_the_family_maximum() -> None:
    code = next_code("E3")
    assert code.startswith("E3") and len(code) == 4


def test_unknown_section_is_an_error() -> None:
    entry = {"rows": "R1", "sections": "3.1, 99.9 (note 4.4)"}
    assert missing_sections([entry]) == ["R1: section 99.9 does not exist"]


def test_renumbering_moves_the_branch_rows_only_on_a_collision() -> None:
    old = [{"rows": "R1", "topic": "a"}]
    base = [*old, {"rows": "R2, R3", "topic": "b"}]
    assert renumbering(base, [*old, {"rows": "R3 to R4", "topic": "c"}], old) == {
        "R3": "R4",
        "R4": "R5",
    }
    assert renumbering(base, [*old, {"rows": "R4", "topic": "c"}], old) == {}


def test_renumbering_keeps_main_entries_main_reworded_after_merge() -> None:
    old = [{"rows": "R1", "topic": "a"}, {"rows": "R2", "topic": "b"}]
    base = [old[0], {"rows": "R2", "topic": "b, see R3"}, {"rows": "R3", "topic": "m"}]
    head = [*old, {"rows": "R3", "topic": "mine"}]
    assert renumbering(base, head, old) == {"R3": "R4"}


def test_renumbering_keeps_a_main_entry_the_branch_amends() -> None:
    old = [{"rows": "R1", "topic": "a"}]
    base = [*old, {"rows": "R2", "topic": "m"}]
    head = [{"rows": "R1", "topic": "a, amended"}, {"rows": "R2", "topic": "mine"}]
    assert renumbering(base, head, old) == {"R2": "R3"}


def test_renumbering_on_a_second_collision_moves_the_branch_rows_in_order() -> None:
    # #2037: the branch holds main's R1164 through an earlier merge and its own R1165, R1166;
    # main then takes R1165 and rewords R1164.
    merged = [{"rows": "R1164", "topic": "main"}]
    base = [{"rows": "R1164", "topic": "main, reworded"}, {"rows": "R1165", "topic": "m"}]
    head = [*merged, {"rows": "R1165", "topic": "x"}, {"rows": "R1166", "topic": "y"}]
    assert renumbering(base, head, merged) == {"R1165": "R1166", "R1166": "R1167"}


def test_code_map_agrees_with_spec_and_catalogue() -> None:
    assert code_map_errors() == []


def test_case_with_row_flags_uncased_row_above_freeze_exit() -> None:
    cased = {
        "R1009": 0,
        "R999999": 1,
        "R1017": 2,
        "R1020": 3,
        "R1042": 4,
        "R1071": 5,
        "R1080": 6,
        "R1081": 7,
    }
    errors = case_with_row_errors(cased)
    assert [e.split()[0] for e in errors] == ["R999999"]


def test_case_with_row_flags_stale_allowance() -> None:
    errors = case_with_row_errors({})
    assert all("remove it" in e for e in errors) and len(errors) == 6


def test_added_rows_are_head_rows_missing_from_base(monkeypatch) -> None:  # type: ignore[no-untyped-def]
    from tools import rows

    monkeypatch.setattr(rows, "base_entries", lambda ref: [{"rows": "R1", "topic": "a"}])
    monkeypatch.setattr(
        rows, "load", lambda: [{"rows": "R1", "topic": "a"}, {"rows": "R2 to R3", "topic": "b"}]
    )
    assert rows.added_rows("main") == {"R2", "R3"}


def test_rewrite_targets_refuse_symlink_components(tmp_path, monkeypatch) -> None:  # type: ignore[no-untyped-def]
    import pytest

    from tools import rows

    checkout = tmp_path / "checkout"
    checkout.mkdir()
    elsewhere = tmp_path / "elsewhere"
    elsewhere.mkdir()
    monkeypatch.setattr(rows, "ROOT", checkout)
    (checkout / "leaf").symlink_to(elsewhere / "missing")
    (checkout / "parent").symlink_to(elsewhere, target_is_directory=True)
    for path in (checkout / "leaf", checkout / "parent" / "manifest.json"):
        with pytest.raises(ValueError, match="symlink"):
            rows.rewrite_target(path)
    with pytest.raises(ValueError):
        rows.rewrite_target(elsewhere / "manifest.json")
    assert rows.rewrite_target(checkout / "regular") == checkout / "regular"


def test_refused_manifest_leaves_row_mapping_retryable(tmp_path, monkeypatch) -> None:  # type: ignore[no-untyped-def]
    import pytest

    from tools import rows

    spec = tmp_path / "spec"
    spec.mkdir()
    cases = tmp_path / "conformance"
    cases.mkdir()
    registry = spec / "rows.toml"
    case = cases / "case.yag"
    for path in (registry, case, tmp_path / "SPEC_QUESTIONS.md"):
        path.write_text("R12")
    (cases / "manifest.json").symlink_to(tmp_path / "absent")
    for key, value in dict(
        ROOT=tmp_path, SPEC=spec, APPENDIX=spec / "a.md", REGISTRY=registry
    ).items():
        monkeypatch.setattr(rows, key, value)
    monkeypatch.setattr(rows, "new_case_files", lambda _: [case])
    with pytest.raises(ValueError, match="symlink"):
        rows.apply_renumbering({"R12": "R13"}, "main")
    assert registry.read_text() == case.read_text() == "R12"


def test_renumbering_skips_a_binary_file_in_a_new_case(tmp_path, monkeypatch) -> None:  # type: ignore[no-untyped-def]
    from tools import conform, rows

    spec = tmp_path / "spec"
    spec.mkdir()
    cases = tmp_path / "conformance"
    cases.mkdir()
    registry = spec / "rows.toml"
    case = cases / "expect.toml"
    archive = cases / "archive.zip"
    for path in (registry, case, tmp_path / "SPEC_QUESTIONS.md"):
        path.write_text("R12")
    archive.write_bytes(b"PK\x03\x04\xff\xfe R12")
    (cases / "manifest.json").write_text("{}")
    for key, value in dict(
        ROOT=tmp_path, SPEC=spec, APPENDIX=spec / "a.md", REGISTRY=registry
    ).items():
        monkeypatch.setattr(rows, key, value)
    monkeypatch.setattr(rows, "new_case_files", lambda _: [archive, case])
    monkeypatch.setattr(conform, "discover", lambda root: [])
    monkeypatch.setattr(conform, "manifest", lambda found, root: {})
    rows.apply_renumbering({"R12": "R13"}, "main")
    assert registry.read_text() == case.read_text() == "R13"
    assert archive.read_bytes() == b"PK\x03\x04\xff\xfe R12"


def test_unreadable_case_stops_renumbering_before_any_write(tmp_path, monkeypatch) -> None:  # type: ignore[no-untyped-def]
    import pytest

    from tools import rows

    spec = tmp_path / "spec"
    spec.mkdir()
    cases = tmp_path / "conformance"
    (cases / "yn" / "run").mkdir(parents=True)
    registry = spec / "rows.toml"
    case = cases / "yn" / "run" / "cited.yn"
    unreadable = cases / "yn" / "run" / "unreadable.yn"
    for path in (registry, case, tmp_path / "SPEC_QUESTIONS.md"):
        path.write_text("# rows: R12\n")
    unreadable.write_bytes(b"# rows: R12\n\xff\xfe\n")
    (cases / "manifest.json").write_text("{}")
    for key, value in dict(
        ROOT=tmp_path, SPEC=spec, APPENDIX=spec / "a.md", REGISTRY=registry
    ).items():
        monkeypatch.setattr(rows, key, value)
    monkeypatch.setattr(rows, "new_case_files", lambda _: [case, unreadable])
    with pytest.raises(UnicodeDecodeError):
        rows.apply_renumbering({"R12": "R13"}, "main")
    assert registry.read_text() == case.read_text() == "# rows: R12\n"
    assert (cases / "manifest.json").read_text() == "{}"
