# 0113: Replay divergence in a function that does not declare it

- Status: accepted
- Research: none; found under #1984, split to #2030 (part of #1973)
- Rows: R1201, R1202, R1332

## Summary

Under `with c = replay(trace)`, an operation that differs from the next trace entry "fails with `ReplayDiverged(task, index, expected, got)`, a typed failure" (7.6, R305). The spec does not say what happens when the function that performs the operation has no `ReplayDiverged` in its failure type. The backends disagree (#2030, main 46391ac): native panics `diverged` (`replay_check` in `yan-mir/src/lower/replay.rs`), the interpreter carries the failure dynamically out of functions that never declared it. A handler is bound at run time, so no static check can tell which functions run under replay. This RFC picks one rule for both backends. It proposes no implementation.

## Decisions

### D1: typed where declared, a panic elsewhere

A diverging operation fails `ReplayDiverged` when the function that performs it declares that failure; the operation then propagates as if written with `?`. In any other function the divergence is a panic of kind `diverged`. Both backends apply the rule. The choice is static per function: it depends on the signature of the function that contains the operation, never on its callers.

Options weighed:

1. Typed where declared, panic elsewhere (recommended). A failure never leaves a function whose signature does not name it, which is the rule every other failure follows (8.1), and 8.3 has no unwinding to carry it further. A divergence in code that did not plan for one is a determinism bug in the program or a wrong trace, which is what a panic is for. It is also what the tools in 7.6 already assume: `yan replay` runs a `main` that declares nothing and reports the first differing operation, and `--to-test` writes a test that "asserts no panic". Native already behaves this way; the interpreter changes.
2. Dynamic propagation to the nearest caller that handles it (the interpreter today). Makes `ReplayDiverged` the one failure that escapes signatures, so `f() -> int` may not return an `int` with no panic. Native would need unwinding or landing pads, which 8.3 excludes, and drops along the way have no drop lists (the leak fixed in #1984 was this shape).
3. Every function that `uses` a replayable capability carries a hidden failure channel. Typed and exact, but it changes the result ABI of most functions, adds a status check after every operation with a live handler too, and ends "common handlers compile to direct calls" (7).
4. Always a panic; remove the typed failure. One path, but a test can no longer assert on a divergence without a child process, R453 loses its failure, and two existing cases change.

- Decision: accepted as recommended (Antonio, "I hereby accept everything without needing to confirm until further notice", message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: pending

### D2: which functions declare it

A function declares the failure when its failure type is `ReplayDiverged` or a union with `ReplayDiverged` as a member. Today the elaborator hooks an operation only when the failure type is exactly `ReplayDiverged` (`replay_hook`, `yan-elab/src/lower/propagate.rs`), so in a function failing `IoError | ReplayDiverged` a divergence panics natively.

Options weighed:

1. Exact type or union member (recommended). Injection into a union is how every other failure reaches a union-typed function (E310, RFC 0108); a function that also fails for its own reasons can still observe a divergence.
2. Exact type only. Matches the code today, but forces a wrapper function around any replayed body that has another failure.

- Decision: accepted as recommended (Antonio, "I hereby accept everything without needing to confirm until further notice", message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: R1332

### D3: the `diverged` panic

`diverged` joins the panic kinds of 8.3. Its payload carries the four fields of `ReplayDiverged` as named operand fields (task path, index, expected, got), and the message names the first differing operation with its source line, the same text `yan replay` prints. Exit status 101.

Options weighed:

1. A kind of its own with the fields (recommended). The panic is the report: a user who replays under `yan run` sees what `yan replay` would show. The runtime already has the kind (`yan-rt/src/abi.rs`), without fields.
2. Reuse `assert` or `unreachable`. No new kind, but the divergence data is lost and tools cannot tell a divergence from a program bug.

- Decision: accepted as recommended (Antonio, "I hereby accept everything without needing to confirm until further notice", message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: pending

### D4: tasks and durable resume

A task body follows D1 by the function that contains it: an operation in a `par` branch of a declaring function fails that branch with `ReplayDiverged`, as `replay_task_diverged` shows today. R453 keeps its text: resumed code that diverges fails with `ReplayDiverged` where the resumed function declares it, and otherwise panics `diverged`; either way the run does not continue past the divergence. How `@yan/durable` marks a run parked after a panic is left to that package's own RFC (not implemented at main 46391ac).

Options weighed:

1. One rule for tasks and durable code (recommended). No second path to keep in step.
2. Durable resume catches a divergence at any depth. Needs option 2 or 3 of D1 for durable code only.

- Decision: accepted as recommended (Antonio, "I hereby accept everything without needing to confirm until further notice", message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: pending

## Spec changes

- 7.6, the R305 paragraph: after "a typed failure", D1 and D2 in two sentences.
- 8.3: `diverged` added to the panic kinds; its operand fields added to the R796 list.
- 9.6.1, R453: "fails with `ReplayDiverged`" gains the reference to 7.6 for the undeclared case.
- 25: no new code.

## Conformance impact

No existing case changes. Listed, not edited:

- `conformance/yn/run/replay_diverged.yn`, `conformance/yn/run/replay_task_diverged.yn`: divergence in a function that declares `fail ReplayDiverged`; unchanged under D1 and D4.
- `conformance/yn/pass/caps/replay_typed_return.yn`: a replay binding in a function with no failure type keeps compiling; D1 adds no static error.
- The other `conformance/yn/run/replay_*.yn` cases and `conformance/yag/run/dist/replay_cluster_ops.yag` do not diverge.

New cases, with the rows: a divergence in a function with no failure type panics `diverged` with the four fields, on both backends (D1, D3); a helper without the failure called from a declaring function still panics (D1); a divergence in a function failing a union with `ReplayDiverged` as a member is caught by `try` (D2).
