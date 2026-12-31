# 0173: Follow-ups from the review of the hardening fixes

- Status: accepted (decided by the lead, 2026-12-10: "Go with the recommendations")
- Research: CodeRabbit's architecture review of the merged hardening PRs #3185, #3191, #3195 and #3211, and the recommendation posted to the lead on 2026-12-10 (this file)
- Decision issue: #3242; implementation: #3243 (D1), #3236 (D2), #3244 (D3), #3245 (D4), #3246 (D5), #3247 (D6), #3248 (D7)
- Rows: R1414 (D1), R1417 (D3), R1419 (D4), R1418 (D5), R1420 (D6); D2 and D7 not yet

## Summary

CodeRabbit's review of the merged hardening PRs found seven behaviour changes that each needed a product
choice rather than a mechanical fix. The follow-up PRs kept the stricter behaviour or left the code as it
was and sent the choice to the lead. He took the recommended option for each on 2026-12-10. Four change what
the spec promises (D1 to D4), two are command-line and store behaviour (D5, D6), and one is a release policy
(D7). Each recommendation takes the option that keeps a refusal visible and a program's meaning the same on
every backend.

## Decisions

### D1: a refused `package.yag` read is an error on that file

Under a served root (MCP and package-serving sessions) the confined reader can refuse a `package.yag`, for
example a symbolic link. The graph builder dropped the package, so its modules were checked with no
manifest and its capability ceiling and foreign-code consent were not applied, without any message.

Options:
- A (chosen): report the refusal on that `package.yag` as an error with a new code in the 19 family; the
  package stays in the graph so its modules stop with it.
- B: keep dropping the package and log the refusal.

- Decision: A (lead, 2026-12-10). The same pattern for a refused `yan.lock` and a refused member listing
  is checked in #3243.

### D2: the agent gate is checked before any archive is fetched

Since #3191 an agent add of a package neither locked nor established resolved the graph, fetching and
unpacking registry archives into the store, before refusing with E004. Before #3191 it refused first.

Options:
- A (chosen): check the gate before resolution fetches anything, the earlier order.
- B: keep the current order and delete the fetched archives after the refusal.

- Decision: A (lead, 2026-12-10). The code is in #3236.

### D3: a record declared as `Ref` is an ordinary record

The ownership checker classified any type spelled `Ref[T]` as the built-in arena reference, which is
copyable, so a module's own `record Ref[T]` was copied implicitly and its owned fields were never dropped.

Options:
- A (chosen): only the built-in arena reference is copyable; a declared `Ref` record moves and is dropped
  like any record.
- B: allow the copy and add a lint.

- Decision: A (lead, 2026-12-10).

### D4: a closure may capture another closure in native code

#3195 made every `let` capture an owned copy, and native code has no way to copy a closure, so a closure
capturing another closure stopped building natively while the checker and the interpreter accept it.

Options:
- A (chosen): the runtime closure interface gains a copy thunk, a function each closure carries that copies
  its environment, so a captured closure is copied with its ownership kept.
- B: refuse the capture at check time with a clear error and document the limit.

- Decision: A (lead, 2026-12-10).

### D5: `yan lock --recover` rebuilds a malformed `yan.lock`

Since #3191 a malformed `yan.lock` blocks `yan lock` too, so publisher history is never dropped silently,
but a lock left broken by an interrupted write can only be deleted by hand.

Options:
- A (chosen): `yan lock --recover` rebuilds the file and prints the publisher records it drops; plain
  `yan lock` keeps refusing.
- B: keep the refusal only.

- Decision: A (lead, 2026-12-10).

### D6: an unreadable store entry stops the search with E020

Since #3211 a read failure other than not-found on an earlier copy of a pinned archive stops the store
search with E020, where before it went on to the next store.

Options:
- A (chosen): keep E020, since an unreadable copy may have been tampered with, and say so in 19.3.
- B: skip it with a warning, try the next store, and still refuse a digest mismatch.

- Decision: A (lead, 2026-12-10).

### D7: the runtime archive carries a version mark

Objects built since #3195 call a runtime function that older runtime archives lack, and `yan build` picks
the archive beside it by file existence, so a partial upgrade or a rollback fails at link time.

Options:
- A (chosen): the runtime archive carries a version mark and `yan build` refuses a mismatched archive
  before linking, with a message naming both versions.
- B: ship the compiler and the runtime only as one unit and support no mixing.

- Decision: A (lead, 2026-12-10).

### Not covered

CodeRabbit's note that `yan lock` and `yan x` disagree when two workspace members provide the same tool
(review of #3191) was not in this batch and stays open.

## Spec changes

- D1: 19.1 (graph reading), 25 (the new code).
- D2: 19.4, agent gate.
- D3: 4 (copy classification of `Ref`).
- D4: 12 or 5, the closure part of the runtime interface.
- D5: 19.1, when the lock is written.
- D6: 19.3, store layout.
- D7: 18 or 22, building a native program.
