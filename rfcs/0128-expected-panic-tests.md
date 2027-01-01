# 0128: Expected-panic tests

- Status: accepted
- Research: #2197, from the completeness gap audit (`docs/research/2026-11-30-completeness-gap-audit.md`)
- Rows: R1337 (D1 and D3 for `ex` lines, in Yan Agent and Yan), R1338 (D5, E620), R1346 (the Yan Core spelling of D1), R1653 (D6); D2 and D4 are open (#4897)

## Summary

A test cannot say that code panics. A panic aborts the process (8.3), an `ex` clause must evaluate
to true (8.4), and `std.test` has no way to expect a panic, so a `pre` violation, a `bounds` panic
or an `overflow` panic can only be found by `--symbolic`, never written down as a test. This RFC
adds an `ex` form, `ex f(0) panics contract`, and a library call, `test.expect_panic(kind, f)`.
Both run the code in a fresh machine (interpreter) or a child process (native) and read the verdict
from how it ended; nothing catches a panic, so 8.3's abort-only rule stands. It also gathers the
panic kinds, today spread over 8.3, 25.12, rows and the runtime, into one closed list.

## Decisions

### D1: `ex E panics kind`

Recommended: an `ex` clause may end in `panics` and a kind name, and optionally a string:

```
ex f(0) panics contract
ex at(xs, 9) panics bounds "index 9"
```

The clause passes when evaluating `E` panics with that kind and, when a string is given, the panic
message contains it. It fails when `E` finishes, or panics with another kind or another message;
the failure shows the expected kind and the `panic(kind): message` that happened. `E` may have any
type, since its value is never produced. The `with` handlers of R210 apply as for any `ex`. A kind
name outside the list of D5 is a new E code of the contract family (8.4), at the name.

Grammar: Yan Agent `"ex" expr ["panics" NAME [STRING]] ["with" ...] NEWLINE`; Yan `contract`
gains `"ex" expr "panics" NAME [STRING]`; Yan Core `"example" Expr ["panics" NAME [STRING]]`.
`panics` is a soft keyword after an `ex` expression in both surfaces; no expression continues with a
bare name, so the form is unambiguous. The kind and the string are part of the item's hash with the
rest of the clause (8.4).

An `ex ... panics` counts as an `ex` for E601 and W813 (R284): it documents the function as well
as an example that returns.

Options weighed: Rust's `#[should_panic(expected = "...")]` (an attribute on a whole test function,
substring match on the message, no kind), pytest's `raises(match=...)` (catches an exception), and
Swift Testing's exit tests (`#expect(processExitsWith:)`, ST-0008, Swift 6.2), which run the body in
a child process and check how it ended. Yan's panics have a closed set of kinds, so the kind is the
primary check and the message is an optional substring, as in Rust; the evaluation is isolated, as
in Swift, because 8.3 forbids catching.

- Decision: accepted as recommended, 2026-11-30, under Antonio's standing instruction of
  2026-11-30 to accept the most correct long-term option (#2197).
- Row: R1337 (Yan Agent and Yan), E620 for an unknown kind (with R1338); cases `cli/test-ex-panics`, `cli/test-ex-panics-unmet`, `cli/test-ex-panics-yn`, `yag/fail/contracts/e620_unknown_panic_kind.yag`, `yn/fail/contracts/e620_unknown_panic_kind.yn`, `yag/pass/contracts/ex_panics_counts_for_e601.yag`, `yn/pass/contracts/ex_panics.yn`. The Yan Core spelling is R1346; cases `yir/pass/example_panics.yir`, `yir/fail/e620_unknown_panic_kind.yir`.

### D2: `std.test.expect_panic`

Recommended: inside a test, `test.expect_panic(kind, f, message_contains = "")` runs `f()` as D3
says and returns when it panicked with `kind` and a message containing `message_contains`.
Otherwise the test fails with the same report as D1. `kind` is `std.test.PanicKind`, a sum with one
unit variant per kind of D5 (`Overflow()`, `DivZero()`, `Contract()`, ...), whose `show` is the kind
name printed in `panic(kind)`. A typed kind makes a misspelling a compile error, where a string
would make it a test that can never pass.

`f` takes no arguments and may use the capabilities of the test that calls it. A test may call
`expect_panic` more than once; each call is isolated on its own.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending (gap #2681 item 1).

### D3: isolation, never catching

Recommended: the code of D1 or D2 runs in a fresh machine on the interpreter and in a child process
on native, never on the caller's stack. The panic aborts that machine or process exactly as 8.3
says (no unwinding, no drops), and the caller reads the kind and message from its panic record.
The child starts with the test's handlers as they stand at the call (the fake `env`, `fs`, `time`,
`rand` and the rest of R1143 to R1147), and nothing it does reaches the caller: writes to a fake
file system, draws from a seeded generator and handler state stay in the child. Its standard output
and error go to the test's output. The verdict depends only on the code and the handlers, so it is
deterministic and cached like any other verdict (18.4).

Options weighed: catching the panic in the same process (`catch_unwind`, pytest), which needs
unwinding and running drops, both of which 8.3 excludes on purpose; and running the whole test in a
child per expected panic, which loses the code before the call. A fresh machine per call keeps 8.3
intact and keeps the test's earlier work.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: R1337 for `ex` lines on the interpreter; `expect_panic` and native are gap #2681 items 1 and 3.

### D4: what the closure may capture

Recommended: the closure of D2 may capture `let` bindings of types that have a canonical encoding
(the encoding R884 hashes), and the test's capabilities; it may not capture a `var`, an `inout`
parameter or a value with no canonical encoding (a handle, a `Ptr`, a closure). A capture outside
these is a new E code at the capture. The child gets a copy of each captured value, decoded from
its encoding. An `ex` clause of D1 needs no rule: its expression has no local bindings to capture.

Swift's exit tests first allowed no captures and then, in ST-0012, values that are `Sendable` and
`Codable`, because the child is a new process and gets its inputs encoded. The same holds for Yan
native; holding the interpreter to the same rule keeps the two backends to one meaning (D6).

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending (gap #2681 item 2).

### D5: one closed list of panic kinds

Recommended: 8.3 holds the one list of panic kinds and 25.12 cites it. The list today is spread
out: 8.3 names ten kinds, 25.12 nine (it lacks `diverged`), rows name `value`, `conversion` (R935),
`shutdown` (R1128) and `supervisor` (R981), and the runtime also panics with `alloc` (a count too
large to allocate) and `crypto_rand` (the operating system generator failed), which no section
names. The list becomes:

`overflow`, `div_zero`, `contract`, `exclusivity`, `bounds`, `shape`, `unreachable`, `assert`,
`deadlock`, `diverged`, `value`, `conversion`, `alloc`, `crypto_rand`, `shutdown`, `supervisor`,
`wire`.

`wire` joins the list too: the interpreter and the abstract machine panic with it when a start
argument of `cluster.spawn` cannot be encoded (R989), a call that has no failure to report it with.

The code on main be15183 also uses kinds that do not join the list, each for a stated reason:

- `match` and `pattern` (interpreter): a `match` with no arm that fits and an irrefutable pattern
  that does not fit. Exhaustiveness checking rules both out, and native panics `unreachable` at the
  same point, so they become `unreachable`.
- `ref` (interpreter): a `Ref` used after its arena was dropped, the run-time net behind E414
  (R1002). E414 rejects every such program, so a run that reaches it is a compiler bug, and it
  becomes `unreachable` with the same message.
- `forged` (MIR, native): reading a capability through a `Ptr`, undefined behaviour of 6.7 item 9.
  Under `--ub` it is reported as that item; without `--ub` the behaviour is undefined, so it is no
  kind a correct program can be tested for.
- `compile_error` and `toolchain` (interpreter): stage-0 `compile_error` (E270) and the `query`
  toolchain capability run at compile time and are reported as diagnostics, never as a run-time
  panic.

A new kind is added to this list by the RFC that introduces it (as #2204 will add `stack`). The
compiler reads the list from one table, which checks D1's kind names and which `PanicKind` of D2 is
tested against.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: R1338, with E620 for a kind outside the list.

### D6: native uses a child process started by exec, not fork

Recommended: on native, `yan test` starts the child by executing the test program again with the
test's id and the call site (the item hash and the index of the `ex` clause or `expect_panic`
call), and passes D4's captured values on a pipe. The Go idiom for testing a process exit re-executes the test
binary with a marker in its environment, and Swift's exit tests launch the test executable again with
the exit test's id.
`fork()` without `exec` is not used: POSIX allows only async-signal-safe functions in the child of a
multithreaded process until it calls `exec`, and Yan's runtime runs worker threads. The interpreter
and native report the same verdict and the same message for the same program.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: R1653; D4's captured values wait for D4. The same message on every backend (item 4) needs no row: each
  message has one text, `yan_rt::panic_text`, and `tools/difftest` compares messages as well as kinds.

## Spec changes

- 8.3: the closed list of D5.
- 8.4: the `panics` form of `ex` and `example` (D1), its verdict, and that it counts for E601.
- 13.1 and 15.1: `panics` soft keyword. 13.2 and 15.2: the grammar of D1.
- 3 (Yan Core `Contract`): `"example" Expr ["panics" NAME [STRING]]`.
- 17 (`std.test`): `expect_panic` and `PanicKind` (D2, D4).
- 18.4: the isolation and caching of D3, and D6's child process.
- 25.12: cites 8.3 for the kinds. 25 (contract family): the two new E codes of D1 and D4.
- Appendix A: rows for D1 to D6.

Cases, one per row: `ex ... panics` run cases in Yan Agent and Yan (a `pre` violation, a `bounds`
index, a message match), an `expect_panic` run case, a case where the expected panic does not
happen (the test fails), and fail cases for an unknown kind and a `var` capture.
