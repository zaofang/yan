# Yan

Yan 言 is a programming language with one core and two syntaxes. **Yan Agent** (`.yag`) is shaped like typed
Python, so language models can write it well. **Yan** (`.yn`) is the syntax people read and write. Both compile
to the same core, Yan Core, so a function written in one can be printed in the other and keeps the same
meaning.

Models already write Python fluently, but Python checks little of what matters in production code. Yan keeps
that familiar shape and adds what a systems language checks: static types, unique ownership with no garbage
collector, declared capabilities for every side effect, and deterministic execution by default. Nothing runs
behind the program's back: no null, no exceptions, no hidden I/O and no language runtime.

## A first look

This is the program `yan new --template cli` writes. It sums the integers on standard input.

```python
"""Prints the total of the integers on standard input, one per line."""

pub def total(lines: list[str]) -> int:
    """The sum of the integers written in `lines`."""
    ex total(["1", "2", "39"]) == 42
    ex total([]) == 0
    t = 0
    for line in lines:
        t += line.int_of()
    return t

pub def main() uses io:
    lines: list[str] = []
    while True:
        line = io.read_line() else break
        lines.append(line)
    io.print(f"{total(lines)}")

def test_negative():
    assert total(["5", "-7"]) == -2
```

A few things differ from Python. `uses io` declares that `main` touches the outside world, and a function that
prints without declaring it is rejected. `ex` lines are examples that `yan test` runs. `else break` says what to
do when `io.read_line` has no line to return.

`yan view --as yn src/main.yag` prints the program in the human syntax. Here is its `total` function:

```
pub total(lines: List[str]) -> int =
  ex total(["1", "2", "39"]) == 42
  ex total([]) == 0
  var t = 0
  for line in lines
    t += line.int_of()
  t
```

## Status

Yan is pre-release. There is no 0.1.0 yet, and the language and toolchain change every week. Work is planned
in milestones, and the [milestones page](https://github.com/zaofang/yan/milestones) shows live progress.

| Milestone | What it delivers | State |
|---|---|---|
| M1 | Yan Agent and its toolchain: `check`, `run`, `test`, `fmt`, the first standard library | Done |
| M1b | Native code: a Cranelift backend and `yan build` | Done |
| M2a | Systems layer and performance, with parity with Rust as the gate | In progress |
| M2b | The full standard library, the package registry and tools | In progress |
| M3 | Self-hosting, a language server, the rest of the human syntax | Early |
| RC | The 0.1.0 release candidate | Early |
| M4 | Proofs through SMT solvers and other depth features | Not started |

Programs run on three backends today: the reference interpreter, a register VM and Cranelift native code. The
interpreter defines correct output.

## Quick start

There is no release to install yet, so build from source. You need Rust (the version is pinned in
`rust-toolchain.toml`) and a C compiler, because the maths library builds C code.

```sh
git clone https://github.com/zaofang/yan && cd yan
cargo build --release -p yan-cli
export PATH="$PWD/target/release:$PATH"

yan new --template cli total && cd total
yan test
printf '1\n2\n39\n' | yan run src/main.yag
printf '1\n2\n39\n' | yan run --backend cranelift src/main.yag
```

The other templates are `library` and `agent-tool`. To learn the language, read
[Getting started](docs/guides/getting-started.md), which walks through six programs, and the programs in
[examples/real](examples/real/README.md). The language specification is in [spec/](spec/README.md).

## How to help

The most useful thing you can do is write a small program and tell us where Yan got in your way. A few kinds of
report are especially valuable:

- a program whose output differs between `yan run`, `--backend machine` and `--backend cranelift`;
- a diagnostic that was confusing or pointed at the wrong place;
- a Python habit that Yan Agent rejects without a clear reason.

Open an [issue](https://github.com/zaofang/yan/issues/new) with the program attached. If you want to work on
code, issues labelled [good first issue](https://github.com/zaofang/yan/labels/good%20first%20issue) and
[help wanted](https://github.com/zaofang/yan/labels/help%20wanted) are the place to start, and the
[contributor guide](docs/guides/contributing.md) lists the commands to build, test and compare backends.

Much of the implementation is written by coding agents working from the specification, with the project lead
owning the spec, the tests and releases. Human contributions follow the same path: an issue, a pull request
and a green CI. [CONTRIBUTING.md](CONTRIBUTING.md) has the details. In short, sign off each commit
(`git commit -s`), mark AI-assisted commits with an `Assisted-by:` trailer, and send changes to `tests/` or
`conformance/` as their own pull request. Language changes start as an RFC in [rfcs/](rfcs/README.md).

Maintainer detail (path ownership, releases, required repository settings) is in
[docs/maintainers.md](docs/maintainers.md).

## Licence

| What | Licence |
|---|---|
| Code: compiler, toolchain, std, runtime support, conformance suite | [Apache-2.0 WITH LLVM-exception](LICENSE) |
| Spec text, docs, tour, book | [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/) |
| Grammars, normative tables, spec code samples | CC-BY-4.0, or Apache-2.0 WITH LLVM-exception |
| Doc examples, `yan new` templates, published eval task statements | [0BSD](https://opensource.org/license/0bsd) |

Programs compiled with Yan belong to their authors. Std and runtime code embedded in them falls under the LLVM
exception, so binaries need no Yan notice. Path-by-path scope is in [LICENSING.md](LICENSING.md). "Yan" and the
言 logo are trademarks claimed by the project lead; see [TRADEMARK.md](TRADEMARK.md). Please read the
[Code of Conduct](CODE_OF_CONDUCT.md), and report security problems as [SECURITY.md](SECURITY.md) describes.

---

<img src="brand/zaofang-avatar.svg" width="20" height="20" alt=""> a zaofang project · 造坊出品
