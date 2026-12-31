# Known gaps

What Yan Agent cannot do yet, as of main `7a63835`, 2026-12-31. The issues are the source of truth: this page lists
what a newcomer meets first and links the rest. Each repro below is a file in
[`examples/real/gaps/`](../../examples/real/gaps/); `docs/guides/check.py` fails when one starts to pass, which is
the signal to delete its entry here. A fixed gap closes its issue; look there before trusting this page past
a week (DL14).

## Hit by ordinary programs

Found by the real-programs sweep ([examples/real/README.md](../../examples/real/README.md)). Each fails on every
backend, at `yan check`.

Fixed since the sweep: #1398 (I001 on a constructor call in a match branch), #1399 (native `list.pop`,
`x in [lit, ...]`, `StrJoin`), #1400 (method call on a module-level const), #1405 (`Sender.close`), #1402 (`list.clear`, `list.remove`, `list.pop(i)`, `dict.pop`), #1404 (a module function no longer captures a method of the receiver's type; 17.2), #1403 (store into a dict held in a record field), #1401 (`.2f`, `04` and the other common f-string specs).

## Backend and checker coverage

| Issue | Gap |
|---|---|
| [#758](https://github.com/zaofang/yan/issues/758) | features that run only on the interpreter; backends refuse with an E-code (`tools.difftest --strict-refusals` lists them) |
| [#1215](https://github.com/zaofang/yan/issues/1215) | `extern` calls beyond integer and `f64` signatures |
| [#1218](https://github.com/zaofang/yan/issues/1218) | comptime closure specialization: inline body, `inout`/`sink` captures, E263 |
| [#1299](https://github.com/zaofang/yan/issues/1299) | `try_send` `Full[T]`: union failure members, duplicate std `Full` |

## Python fidelity, packages and tooling

| Issue | Gap |
|---|---|
| [#709](https://github.com/zaofang/yan/issues/709) | `yan import` of Python methods and the remaining N-codes |
| [#767](https://github.com/zaofang/yan/issues/767) | package manager: directory indexes only |
| [#908](https://github.com/zaofang/yan/issues/908) | `yan mcp package` leftovers (RFC 0062) |
| [#899](https://github.com/zaofang/yan/issues/899) | `yan new` leftovers and proposed goldens |
| [#877](https://github.com/zaofang/yan/issues/877) | release pipeline holes |
| [#992](https://github.com/zaofang/yan/issues/992) | `std.sim`: PCT and `check_trace` |

## Standard library

| Issue | Gap |
|---|---|
| [#4847](https://github.com/zaofang/yan/issues/4847) | `fs.write`, `append`, `read_bytes`, `read_all`, `exists` and `remove`: no program can write a file yet |
| [#4846](https://github.com/zaofang/yan/issues/4846) | `net` on the host: only `mem_net` works, in the interpreter |
| [#377](https://github.com/zaofang/yan/issues/377) | the modules of section 17 that do not exist yet, among them `http`, `tls`, `table`, `array` and `decimal` |

## Spec debt and research

| Issue | Gap |
|---|---|
| [#1273](https://github.com/zaofang/yan/issues/1273) | implementation and cases for the one-batch rows R1002 to R1009 and E333 |
| [#825](https://github.com/zaofang/yan/issues/825) | diagnostic codes in the spec or catalogue with no crate symbol |
| [#1119](https://github.com/zaofang/yan/issues/1119) | tracker for forum-ranked gaps, after M1: Yan Meta (#1121), live programming (#1122), size arithmetic in types (#1123), rank polymorphism (#1124), one-shot effect handlers (#1125), proofs (#1126) |

Picking one up: the [contributor guide](contributing.md) gives the order of work. Found a new hole? File it as
a numbered item in the nearest gap issue, with a repro under `examples/real/gaps/`.
