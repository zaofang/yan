# 0153: Run with type errors in development builds

- Status: accepted
- Research: [What yan can take from Roc](../docs/research/2026-11-30-roc.md)
- Rows: pending (#2405)

## Summary

A program with a hole runs in development builds (21.2), but a program with a type error does not,
even though the checker already marks the failing expression and keeps checking around it (R291).
Roc closes that gap: `roc` and `roc test` run even with type mismatches, each rejected node becomes a
runtime error reached only if execution gets there, and the command still exits nonzero so CI fails
(Roc mini-tutorial, "nonblocking compilation"; `design.md`, "Every Rejection Is Explicit Recovery",
read 2026-11-30). This RFC lets `yan run` and `yan test` in development builds execute a package whose
only errors are marked name and type errors, with each marked node a panic when reached. Release builds,
`--strict` and every safety check stay as they are. The main payoff is the edit loop, for people and
for models: after one bad edit, the tests that do not reach it still run and still report.

## Decisions

### D1: what a marked node does when reached

Options:

1. Evaluate it like a hole: an indeterminate value that propagates (21.2).
2. Panic when reached, with a new panic kind.
3. No change: any error blocks running.

A hole has an expected type, so its indeterminate value has a type and every operation on it is
defined. A marked node has the error type: matching on it, indexing with it or passing it to a
monomorphized callee has no defined lowering, so option 1 would need a second, ad hoc semantics in both
backends. Roc chose to crash for the same reason, and its design note says that every rejection must
produce explicit recovery data at the checker boundary so later passes never improvise.

Recommendation: option 2. A marked expression lowers to a panic of a new kind `rejected` whose message
is the diagnostic's line rendering (R294) and whose span is the diagnostic's. Every binder whose value
comes from a marked expression is marked, and a call with a marked argument is itself marked, so the
panic happens at the first marked node on the executed path and nothing downstream sees an error-typed
value. The closed list of panic kinds (8.3, RFC 0128) gains `rejected`; `ex E panics kind` and
`test.expect_panic` may not name it, since a test that passes only by reaching a type error is not a
test.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D2: which errors allow a run

Running ill-typed code is only acceptable if it can never break the guarantees of law 2. A missing
move check, exclusivity check or capability argument could let the run read moved-from storage, race,
or reach the host without a grant.

Recommendation: a run proceeds only when every error in the reachable program is one that R291 recovers
by marking: name resolution, typing, arity and the like, including E017 for unsupported constructs
(R649). Any error from ownership and exclusivity (section 4), capabilities, ceilings and handlers
(section 7), `unsafe` and FFI (section 12), contracts proven at compile time (section 8.6) or the
profile checker (17) blocks the run as today. A marked expression's region is skipped by those later
analyses (R291 already says later phases skip marked subtrees), so the rule is: the safety analyses
must pass on everything that is not marked. Signatures are part of this: an item whose header fails to
check is marked whole, and every use of it is marked at the use, as in Roc.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D3: commands, builds and exit status

Recommendation:

- `yan run` and `yan test` in development builds run as D1 and D2 allow. They print every diagnostic
  first, then run, and exit nonzero even if the program or every test succeeds. `yan run --strict` and
  `yan test --strict` keep today's behaviour (no run on any error).
- `yan check` is unchanged. `yan check && yan run` stays the way to gate a run on a clean check.
- Release builds, `yan build --release`, `yan publish` and native release artifacts reject any marked
  node, as release builds reject holes (E702); the rejection reuses the original diagnostic, so no new
  code is needed for it.
- Both backends implement it. The interpreter and the native dev build (Cranelift) lower a marked node
  to the same panic, and the differential runner compares them.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D4: tests, verdict cache and approvals

A run with errors is evidence about the unaffected code only.

Recommendation: a test whose reachable items include a marked node fails with `rejected` if it reaches
one, and is reported as "ran with errors" if it passes without reaching one. Neither verdict is stored
in the test verdict cache (18.4) nor accepted by `yan approve tests` (R300). Tests whose reachable items
contain no marked node are cached as today, since their key is unchanged by the error elsewhere.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D5: the agent channel

The MCP `run` and `test` tools return the diagnostics (R295) together with the run output and the list
of tests that reached a marked node, so a model sees in one round which failures are the edit and which
are pre-existing. Recommendation: adopt, and measure with the R567 harness whether repair rounds per
solved task fall; report the figure before the row is numbered.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
## Evidence and risks

- Roc ships this as a stated design principle, and its own page says the implementation is only partly
  done and "often errors out". The lesson taken here is the design note's: recovery must be decided in
  the checker, never in later passes.
- Hazel runs incomplete programs around holes; yan already adopted that for holes (21.2).
- GHC's `-fdefer-type-errors` defers type errors to run time the same way (each becomes a runtime
  exception when evaluated), as an opt-in flag. yan makes it the development default but keeps the
  nonzero exit, `--strict` and the release rejection, so a deferred error can never ship.
- Risk: users ignore the nonzero exit. Mitigation: the diagnostics print before any output, and CI
  fails.

## Spec changes

8.3 (panic kind `rejected`), 18 (R291 recovery feeds a run; `yan run`, `yan test`, `--strict`; verdict
cache and approvals), 21.2 (development builds run marked nodes as well as holes), 21.4 (MCP run and
test results), 24 (conformance cases: a run with a marked node on the path and off it, on both
backends).
