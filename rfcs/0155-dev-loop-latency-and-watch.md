# 0155: Dev-loop latency target, watch mode and the default for hot reload

- Status: accepted
- Research: [What yan can take from Roc](../docs/research/2026-11-30-roc.md)
- Rows: pending (#2405)

## Summary

yan's only compiler-speed targets compare the self-hosted compiler with stage 0 (RFC 0082 D13, R1054);
nothing says how fast the edit-to-run loop must be. Section 18 promises incremental builds and hot
reload through a debug jump table (M2), but has no watch mode, and the lead's card of 2026-11-13 sent
hot-reload state migration to its own RFC (#1122). Roc states the loop as a product goal: cached builds
"almost always complete in under 1 second on the median computer", the default `roc app.roc` runs on a
dev backend with hot loading, `roc check` and `roc test` take `--watch`, and dev builds use a lowering
chosen only for build time and a linker that patches the previous executable (roc-lang.org/fast and
`design.md`, read 2026-11-30). This RFC sets a measurable latency target that respects DL10, adds watch
mode, fixes the default while #1122 is open, and records which of Roc's build-time techniques yan
should measure before adopting.

## Decisions

### D1: the target and how it is measured

DL10 allows only callgrind instruction counts as performance claims; wall time is advisory. A wall-time
target like Roc's cannot be gated here. What a fast loop really needs is incrementality: the work after
a small edit must not grow with the package.

Recommendation: two gated properties and one advisory figure, on the reference corpus (the conformance
corpus and the self-hosted compiler's sources):

1. **Size-invariance.** After a body-only edit of one non-`pub` item, the toolchain's instruction count
   from invocation to the first instruction of user code (`yan run`, interpreter and native dev build)
   varies by at most 10 percent between a package of 1,000 lines and one of 100,000 lines.
2. **Fraction of a cold build.** The same count is at most 2 percent of a cold build's count for the
   same package and backend.
3. **Advisory wall time.** The median of 10 runs on the quiet host is recorded with each figure, with
   Roc's 1 second as the reference point; it is reported, never gated.

Following the order of work, the figures are recorded from M1 and gated from RC, beside RFC 0082 D13's
targets. A `bench/devloop` harness generates the edit and runs the measurement; each figure carries its
commit and date (DL14).

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D2: watch mode

Recommendation: `yan check --watch`, `yan test --watch` and `yan run --watch` re-run on every save of a
package source file. `yan test --watch` re-runs only the tests whose verdict-cache key changed (18.4).
Over MCP, `watch` is a subscription that streams diagnostics records (R295), so an agent loop sees each
edit's result without a new call. Watch mode uses the same query database as a single run, so it adds
no second incremental path (practice 12).

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D3: what `yan run --watch` does on a change while #1122 is open

Options:

1. Restart the process on each change.
2. Hot-swap changed functions through the debug jump table (18, M2).

Restarting is always correct. Hot swapping a function whose types, captured state or capability
bindings changed needs the state-migration semantics that #1122 is to define. Recommendation: option 1 is the default. `--hot` opts into
swapping only items whose signature, types reachable from live values, and handler bindings are
unchanged, and falls back to a restart otherwise, saying so. #1122 decides whether swapping becomes the
default.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D4: a second, build-time-only lowering (Roc's "boxy" strategy)

Roc compiles each generic function once with runtime type descriptors and method dictionaries in dev
builds, because monomorphization costs build time. yan monomorphizes everywhere (10) and already has an
interpreter for the fastest path. A second lowering would be one more place for interpreter and native
results to drift, against the differential discipline in CLAUDE.md. Recommendation: do not add one now.
Revisit only if D1's figures show monomorphization above a third of the edit-to-run count on the native
dev path, as a one-day spike with a go/no-go number.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D5: link time (Roc's patching dev linker)

Section 18 already links debug builds with wild, ld-prime and lld-link. Recommendation: measure link
share inside D1's figure; only if linking exceeds a quarter of edit-to-run on the reference corpus,
spike an incremental link that patches the previous executable, as Roc's "Fast Dev Link" does.
Otherwise no change.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
## Evidence

- Roc: cached-build goal, dev backend, hot loading, watch flags, "boxy" lowering "exists for one reason:
  build time", Fast Dev Link (roc-lang.org/fast; `design.md` sections on runtime lowering, fast dev
  link, hot loading and watch mode).
- Rust's compile times were a stated reason for moving its compiler to Zig (Feldman,
  2025-02-04), which shows how much the loop weighed in that project.
- Forum ranking study (2026-11-13): live programming and hot reload rank third among community asks
  (#1122).

## Spec changes

18 (watch flags; `--hot`; the devloop harness), 22 (devloop bench under `bench/`), 23 (D1's figures
recorded from M1, gated at RC), 21.4 (MCP watch subscription).
