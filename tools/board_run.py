"""Run a program that has no operating system on an x86-64 Linux host (17.1, RFC 0256).

uv run python -m tools.board_run PROGRAM [--depth]

The kernel runs the program under trace. Just before the program ends, what it left in its memory is
read there, since a board has nowhere to write. The memory beneath its stack is filled first, so
what the program changed of it gives a depth that it reached. `--depth` steps through every
instruction instead and gives the greatest depth.
"""

import argparse
import ctypes
import json
import os
import re
import signal
import struct
from dataclasses import asdict, dataclass
from pathlib import Path

TRACEME, CONT, STEP, GETREGS, SETOPTIONS = 0, 7, 9, 12, 0x4200
AT_EXIT, KILL_WITH_US = 0x40, 0x100000
EXITS = signal.SIGTRAP | 6 << 8
REGISTERS = struct.Struct("27Q")
RSP = 19
# How far beneath the stack a program is looked for, and what lies there first.
BENEATH = 1 << 20
FILL = 0xA5
# The records are among the first blocks of the board's memory.
MOST = 16 << 20
# How `tools/board/board.yn` starts the record of each kind, and the longest one it makes.
START = struct.Struct("<QQ")
FIRST, SECOND = 6510615555426900570, 11936128518282651045

LIBC = ctypes.CDLL(None, use_errno=True)
LIBC.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
LIBC.ptrace.restype = ctypes.c_long


@dataclass(frozen=True)
class Left:
    """What the program left in the records of kinds 1, 2 and 3, its status and a stack depth."""

    out: str | None
    err: str | None
    end: str | None
    status: int
    depth: int


def ptrace(request: int, pid: int, data: object = None) -> None:
    if LIBC.ptrace(request, pid, None, data) == -1:
        raise OSError(ctypes.get_errno(), f"ptrace({request})")


def writable(pid: int) -> bytes:
    """The start of each part of the program's own memory that it can write, its stack left out."""
    maps = Path(f"/proc/{pid}/maps").read_text()
    out = b""
    with Path(f"/proc/{pid}/mem").open("rb", 0) as memory:
        for line in maps.splitlines():
            m = re.match(r"([0-9a-f]+)-([0-9a-f]+) rw.. \S+ \S+ \S+\s*(.*)", line)
            if m and m[3] != "[stack]":
                start, end = int(m[1], 16), int(m[2], 16)
                out += os.pread(memory.fileno(), min(end - start, MOST), start)
    return out


def reached(pid: int, top: int) -> int:
    """How deep the program wrote."""
    with Path(f"/proc/{pid}/mem").open("rb", 0) as memory:
        left = os.pread(memory.fileno(), BENEATH, top - BENEATH)
    return len(left.lstrip(bytes([FILL])))


def record(memory: bytes, kind: int) -> str | None:
    at = memory.find(START.pack(FIRST + kind, SECOND - kind))
    if at < 0:
        return None
    (size,) = struct.unpack_from("<Q", memory, at + START.size)
    return memory[at + 24 : at + 24 + size].decode(errors="replace")


def run(program: Path, *, depth: bool = False) -> Left:
    """Run `program` to its end, or until a signal stops it."""
    pid = os.fork()
    if pid == 0:
        try:
            LIBC.ptrace(TRACEME, 0, None, None)
            os.execv(program, [str(program)])
        finally:
            os._exit(127)
    registers = ctypes.create_string_buffer(REGISTERS.size)

    def stack() -> int:
        ptrace(GETREGS, pid, ctypes.addressof(registers))
        return int(REGISTERS.unpack(registers.raw)[RSP])

    _, state = os.waitpid(pid, 0)
    if not os.WIFSTOPPED(state):
        raise OSError(f"{program} does not run")
    ptrace(SETOPTIONS, pid, AT_EXIT | KILL_WITH_US)
    top = low = stack()
    memory = b""
    with Path(f"/proc/{pid}/mem").open("wb", 0) as beneath:
        os.pwrite(beneath.fileno(), bytes([FILL]) * BENEATH, top - BENEATH)
    deep = 0
    while os.WIFSTOPPED(state):
        if state >> 8 == EXITS:
            memory = writable(pid)
            deep = top - low if depth else reached(pid, top)
        elif depth:
            low = min(low, stack())
        got = os.WSTOPSIG(state)
        pass_on = got if got != signal.SIGTRAP else 0
        ptrace(STEP if depth and not memory else CONT, pid, pass_on)
        _, state = os.waitpid(pid, 0)
    return Left(
        out=record(memory, 1),
        err=record(memory, 2),
        end=record(memory, 3),
        status=os.waitstatus_to_exitcode(state),
        depth=deep,
    )


def main() -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.add_argument("program", type=Path)
    ap.add_argument("--depth", action="store_true")
    args = ap.parse_args()
    print(json.dumps(asdict(run(args.program, depth=args.depth))))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
