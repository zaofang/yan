from pathlib import Path

import pytest

from tools import props_front


def test_reader_copy_is_current() -> None:
    current = props_front.TARGET.read_text(encoding="utf-8")
    assert props_front.render(current) == current, "run: uv run python -m tools.props_front"


def test_render_keeps_the_head_and_replaces_the_copy(tmp_path: Path) -> None:
    for s in props_front.SOURCES:
        (tmp_path / s).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / s).write_text(f"-- {Path(s).stem}", encoding="utf-8")
    out = props_front.render("tests\n" + props_front.MARKER + "old copy\n", tmp_path)
    assert out == "tests\n" + props_front.MARKER + "\n-- core_lex\n-- core_parse\n-- core_print\n"


def test_render_needs_the_marker() -> None:
    with pytest.raises(ValueError):
        props_front.render("no marker\n")
