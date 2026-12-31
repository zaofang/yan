import pytest

from tools.wasm_rt import EXPORT, IMPORT, count, number

HEAD = b"\0asm\1\0\0\0"


def test_a_number_may_take_several_bytes() -> None:
    assert number(b"\xe5\x8e\x26", 0) == (624485, 3)
    assert number(b"\x05\x07", 1) == (7, 2)


def test_the_entries_of_a_section_are_counted() -> None:
    custom = b"\0\x03\x01ab"
    exports = b"\x07\x05\x01\x01f\x00\x00"
    module = HEAD + custom + exports
    assert count(module, EXPORT) == 1
    assert count(module, IMPORT) == 0
    assert count(HEAD + b"\x02\x07\x01\x01e\x01f\x00\x00", IMPORT) == 1


def test_another_file_is_no_module() -> None:
    with pytest.raises(ValueError):
        count(b"\x7fELF", IMPORT)
