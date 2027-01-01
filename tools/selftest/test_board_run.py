import platform
import subprocess
import sys
from pathlib import Path

import pytest

from tools.board_run import FIRST, SECOND, START, record, run

HERE = sys.platform == "linux" and platform.machine() == "x86_64"
# Leaves `hi` in a record, goes some 4,000 bytes deep and ends with status 3.
PROGRAM = f"""
unsigned long left[4];
static __attribute__((noinline)) void deep(void) {{
  volatile char block[4000];
  block[0] = 1;
}}
__attribute__((force_align_arg_pointer)) void _start(void) {{
  left[2] = 2;
  left[3] = 'h' | 'i' << 8;
  left[1] = {SECOND - 1}ul;
  left[0] = {FIRST + 1}ul;
  deep();
  __asm__ volatile("syscall" : : "a"(231), "D"(3));
}}
"""


def test_a_record_is_found_by_its_kind() -> None:
    memory = b"before" + START.pack(FIRST + 2, SECOND - 2) + b"\x03\0\0\0\0\0\0\0yesno"
    assert record(memory, 2) == "yes"
    assert record(memory, 1) is None


@pytest.mark.skipif(not HERE, reason="an x86-64 Linux host runs it")
def test_a_program_without_a_library_runs(tmp_path: Path) -> None:
    source, program = tmp_path / "board.c", tmp_path / "board"
    source.write_text(PROGRAM)
    flags = ["-O1", "-static", "-nostdlib", "-fno-stack-protector"]
    subprocess.run(["cc", *flags, str(source), "-o", str(program)], check=True)
    left = run(program)
    assert (left.out, left.err, left.end, left.status) == ("hi", None, None, 3)
    depth = run(program, depth=True).depth
    assert 3800 <= depth < 4200
    # A function that calls nothing may use 128 bytes beneath the stack pointer.
    assert 3800 <= left.depth <= depth + 128


@pytest.mark.skipif(not HERE, reason="an x86-64 Linux host runs it")
def test_a_file_that_is_no_program_is_an_error(tmp_path: Path) -> None:
    with pytest.raises(OSError, match="does not run"):
        run(tmp_path / "none")
