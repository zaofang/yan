from tools import difftest
from tools.difftest import Outcome


def test_frames_are_ignored() -> None:
    a = "panic(overflow): 9 + 1 overflows i64\n  at main x.yir:1:1\n"
    b = "panic(overflow): 9 + 1 overflows i64\n"
    assert difftest.diagnostics(a) == difftest.diagnostics(b)


def test_panic_message_differs() -> None:
    # An `ex ... panics kind "text"` matches the message, so it is compared (#2681 item 4).
    a = "panic(bounds): index 9 is out of range for length 2\n"
    b = "panic(bounds): index out of range\n"
    assert difftest.diagnostics(a) != difftest.diagnostics(b)


def test_panic_kind_differs() -> None:
    assert difftest.diagnostics("panic(bounds): x\n") != difftest.diagnostics(
        "panic(overflow): x\n"
    )


def test_refusal_is_its_own_field() -> None:
    oracle = Outcome("1\n", 0, "")
    got = Outcome("", 2, "yan: not supported yet: type `X` in native code\n")
    assert [m.field for m in difftest.compare("p", "cranelift", oracle, got)] == ["refused"]


def test_e017_refusal_is_its_own_field() -> None:
    oracle = Outcome("1\n", 0, "")
    got = Outcome(
        "",
        1,
        "E017 m.yag:9:48 main: `[` call of `std.list.repeat` in native code: "
        "not supported by this toolchain yet\n",
    )
    assert [m.field for m in difftest.compare("p", "cranelift", oracle, got)] == ["refused"]


def test_e017_on_both_sides_is_no_refusal() -> None:
    same = Outcome("", 1, "E017 m.yag:3:1 main: `x` a thing: not supported by this toolchain yet\n")
    assert difftest.compare("p", "cranelift", same, same) == []


def test_fields_compared() -> None:
    oracle = Outcome("1\n", 0, "")
    got = Outcome("2\n", 1, "")
    assert [m.field for m in difftest.compare("p", "b", oracle, got)] == ["stdout", "exit"]


def test_differential_programs_are_run() -> None:
    # A divergence no conformance case prints is caught by a program of examples/difftest (#2868).
    progs = dict(difftest.programs())
    assert progs["examples/difftest/derived_ord.yag"] == []
    # One that needs an `ffi` module sits under ffi/ (#4079).
    assert progs["examples/difftest/ffi/show_ptr.yn"] == []
