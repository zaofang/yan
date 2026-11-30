from tools import ownergrid


def test_every_position_lowers() -> None:
    for p in ownergrid.POSITIONS:
        moves, observe = ownergrid.position(p, "v")
        assert moves and observe


def test_cells_skip_impossible_combinations() -> None:
    names = {c.name for c in ownergrid.cells()}
    assert "bind__temp__none" in names
    assert "bind__temp__same" not in names
    assert "bind__binder__outer" not in names
    assert len(names) == len(ownergrid.cells())


def test_program_moves_the_source_then_uses_it_again() -> None:
    src = ownergrid.program(ownergrid.Cell("sink_arg", "owned", "same"))
    body = src[src.index("def cell") :]
    assert body.index("m = sink(v)") < body.index('n += f"{v}".char_count()')


def test_binder_runs_inside_its_arm() -> None:
    src = ownergrid.program(ownergrid.Cell("bind", "binder", "none"))
    assert "        case A(s=b):\n            y = b\n" in src


def test_rejected_cell_becomes_a_fail_case() -> None:
    c = ownergrid.Cell("bind", "owned", "same")
    diags = (("W812", "15", "4"), ("E413", "17", "9"))
    text = ownergrid.case(ownergrid.Result(c, "rejected", "E413 at 17:9", diags))
    assert text.startswith(
        "# spec: 4.2\n# rows: R1\n# expect: W812 at 21:4\n# expect: E413 at 23:9\n"
    )
    lines = text.splitlines()
    assert lines[22] == ownergrid.program(c).splitlines()[16]


def test_ran_cell_records_stdout() -> None:
    c = ownergrid.Cell("bind", "owned", "none")
    text = ownergrid.case(ownergrid.Result(c, "ran", "1\n"))
    assert "# stdout:\n# 1\n" in text
