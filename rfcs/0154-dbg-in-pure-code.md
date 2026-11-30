# 0154: `dbg` in any function, including pure ones

- Status: accepted
- Research: [What yan can take from Roc](../docs/research/2026-11-30-roc.md)
- Rows: pending (#2405)

## Summary

Yan has no debugging print. Printing needs `uses io` (or `log`), so looking at a value inside a
`uses none` function means adding a capability to that function and to every caller up to `main`, and
in Yan Agent and on `pub` items in Yan that is a signature change (7.2). Law 9 says depth is additive:
adding a check should never force rewriting code that does not use it, and a temporary print is the
plainest case. Roc allows `dbg` and `expect` in pure functions because "these outputs are intended to be
for the programmer only. By design, program behavior should never depend on them" (langref
`functions.md`, read 2026-11-30). This RFC adds `dbg(x)`, which returns `x` unchanged and writes the
call's location and the value to a debug stream, is allowed in any function in development and test
builds, and is rejected in release builds.

## Decisions

### D1: what `dbg` is

Options:

1. A built-in function `dbg(x: T) -> T` in the prelude, taking and returning ownership, so it can wrap
   any expression without a copy (`y = dbg(f(x))`).
2. A statement form (`dbg x`), as in Roc.
3. A capability (`uses debug`), so it follows the usual rules.

Option 3 brings back the signature change this RFC removes. Option 2 cannot wrap an expression, which is
the common use, and adds grammar to both surfaces. Rust's `dbg!` and Roc's `dbg` both return the value.

Recommendation: option 1, spelled `dbg(x)` in Yan Agent, Yan and Yan Core. It is not a capability and
appears in no `uses`. It is visible at its call site, so law 4 is kept in spirit: the effect is named
where it happens, and it is not program I/O.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D2: what it prints and where

Recommendation:

- Each call writes one record: `file:line:col`, the source text of the argument, the task path when not
  the root task, and the value. The value prints through `Show` when `T` implements it; otherwise
  through a structural printer that `std.meta` derives from `info(T)` (10), so no type needs a derive
  to be debugged.
- `Secret[T]` prints `Secret(***)` and `Untrusted[T]` prints with its marker, as `Show` does (17); the
  structural printer never looks inside them. Views print their elements, never addresses.
- Output goes to the process's standard error, not to the `io` capability. Under `yan test` it goes into
  the test's captured output (7.3 test handler set). It is never recorded in a trace (7.6): replay
  reproduces it because the run is deterministic.
- In a `par` branch, records are buffered per task and committed in source order at the join, as the
  split class does for `io` and `log` (7.1, 9.2), so captured test output stays deterministic. A
  cancelled branch's records are kept, unlike `io`, because they are for debugging the cancellation.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D3: determinism and the meaning of the program

`dbg` returns its argument and nothing the program can read depends on its output, so results are
unchanged under law 7 and DL11. Recommendation: state this as a rule the optimizer may rely on in
development builds: a `dbg` call is a use of its argument and an ordering point for its own output, but
not a capability operation, so it does not change the may-wait bit (R1042), sharing classes or handler
resolution. At stage 0, a `dbg` call reached during evaluation emits an info record in the diagnostics
stream, and emits nothing when the stage-0 query result is cached, as Roc accepts for compile-time
evaluation.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D4: release builds and published packages

Recommendation: a `dbg` call in a release build is rejected with a new E code in E702's family, as
holes are with E702. `yan publish` rejects a package that contains one, since a dependent's release
build would fail on it. `yan check --strict` reports it as a warning-denied lint so CI can keep it out
of main. An `auto` fix (R292) removes the call and keeps its argument.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D5: Yan Agent

Python has no `dbg`; models use `print`. Today a `print` in a function without `uses io` is E301, and
its fix inserts `uses io` up the chain. Options: leave it; or have the lenient reader rewrite `print` in
a function without `io` to `dbg`. The second changes meaning silently and conflicts with law 8's rule
that the lenient reader only normalizes listed deviations. Recommendation: leave the reader alone; give
E301 on a `print` in a function without `io` a second `choice` fix, "use `dbg` instead", and measure
with the R567 harness whether it reduces repair rounds before the row is numbered.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
## Evidence

- Roc: `dbg` and `expect` allowed in pure code; output may be shown only at compile time or optimized
  away (langref `functions.md`).
- Rust: `dbg!` returns its argument, writes to stderr with location; Clippy's `dbg_macro` lint keeps it
  out of committed code, the role D4 gives the release rejection.
- Haskell's `Debug.Trace` shows the cost of the alternative: an untyped escape hatch whose output order
  follows laziness. D2's ordered commit avoids that.

## Spec changes

7 (`dbg` is not a capability; ordering in `par`), 15 and 13 (prelude name in both surfaces), 17
(prelude and the structural printer in `std.meta`), 18 (stage-0 info record; `--strict`; `yan publish`),
21.2 (release rejection beside E702), 25 (one new E code), 24 (cases: pure function, `par` ordering,
`Secret`, release rejection).
