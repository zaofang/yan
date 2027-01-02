# 0086: Native pool for plain `par`

- Status: accepted
- Research: assessment 2026-11-17 (`reports/2026-11-17-yan-core-innovation-assessment.md`), issue #1584
- Rows: R1072, R1073, R1088 to R1090, R1304, R1305

## Summary

Plain `par` runs sequentially in native code today: MIR lowers each branch inline with `Arm` events
(`yan-mir/src/lower/stmt.rs`), and only `par concurrent` has a scheduler (`yan-rt/src/sched.rs`).
Spec 6.7 and 9.1 say `pool` is fork-join over OS threads and that results never depend on thread
count. This RFC proposes how native code gets a real pool without changing any result, so the
thread-count matrix of #1584 has something to test. The interpreter needs a different design (its
values are `Rc`) and is a separate RFC.

## Decisions

### D1: plain `par` arms are outlined over a heap frame; the runtime decides

`sched` is a runtime value, so MIR cannot choose a form per call site. A pool-safe arm of a plain
`par` is outlined as `g$armK(frame) -> i64` (`yan-mir/src/pool.rs`, a new module, practice 5). The
frame is a heap block with the arms' code addresses, then one word per local of `g`, as in the
coroutine frames of RFC 0043 (`co.rs`). At the fork, `PoolBegin` answers at run time: 0 keeps the
inline arms and their `Arm` events (`sequential`, `seeded`, `explore`, the machine, the
interpreter, and any `par` inside a worker); 1 stores the locals live into the arms, `PoolRun`
runs arm `k` as `resume(frame, k)` on a worker of the `yan-rt` pool and waits for all of them, and
the locals the arms define that the join reads are loaded back. Sharing classes (6.5) make branch
writes disjoint and shared reads immutable, so no merge step is needed; two arms defining one local
the join reads keep the inline path. Branches of a plain `par` do not suspend, so no coroutine
variant of `g` is built.
Recommendation: outline the arms over a frame and keep the inline path as the reference.

- Decision: amended from "outline into functions" to D1' (task region), accepted as recommended (Antonio, 2026-11-17); D1 text amended again in the S1 PR (#1584) to this mechanism, because the `par concurrent` dispatcher is a state machine in one native frame and its locals are not shared memory (lead-owned RFC text, no change of intent)

### D2: fork-join with ordered commit, no stealing in v1

`yan-rt` gets a pool of N workers (default one per core, `pool(threads = n)`, and a process override
for the matrix). Branch 0 runs on the forking thread, branches 1..n are queued, and the join waits
for all. Branch results commit in branch order at the join (sharing classes, 6.5), so a result never
depends on which worker ran what. The heartbeat promotion of R481 is a later optimisation, because
it changes cost, not results. Recommendation: ship the simple form first and keep R481 for the
"fast" stage.

- Decision: accepted as recommended (Antonio, 2026-11-17)

### D3: failure and cancellation follow source order

If several branches fail, the failure of the lowest branch index is the result, as under
`sequential`. A failure sets a cancel flag that later branches poll at the points where
`par concurrent` already checks it; branches that finished their work still drop their locals
before the join returns. Panics abort as they do today. Recommendation: lowest index wins, so the
matrix can compare exit status byte for byte.

- Decision: accepted as recommended (Antonio, 2026-11-17)

### D4: runtime state must be per worker or atomic

`yan-rt` has `thread_local!` state in `abi`, `actor`, `bytes`, `civil`, `fshandler`, `loghandler`,
`regex`, `sched` and `timeabi`, and a counting allocator in `heap.rs`. A worker thread starts with
fresh thread-local state seeded from the forking task (handlers bound by `with` are copied by
reference where they are `Sync`, otherwise the branch is refused at compile time). The allocator
counters become atomic. Recommendation: audit each site before the pool lands and list any site that
cannot be per worker as a numbered gap; a branch that reaches one of them is E-coded, not silently
serial (practice 13).

- Decision: accepted as recommended (Antonio, 2026-11-17)

### D5: only checked-safe branches go to the pool

A branch is eligible when the Send/Sync/Freeze checks already pass for its captures
(`yan-core/src/auto_traits.rs`) and it holds no `@linear` or custom-`Drop` root across the fork.
Everything else runs inline and reports a lint, so the speedup never trades soundness. S1 checks
the MIR instead: an arm with a nested `par`, an exit other than reaching its end or a panic, an
`Rt` call not on `RtFn::pool_safe`, an indirect call, an atomic or an address-taken local, or a
callee that fails the same test, stays inline. The Send/Sync lint and the `?`-exit arms follow. This depends
on INNOV-2 (#1583): native-live and `--ub` sweeps must be clean before shared state is released to
threads.
Recommendation: land the pool behind that gate and keep it off for programs that fail it.

- Decision: accepted as recommended (Antonio, 2026-11-17)

### D6: the matrix is the acceptance test

CI runs the deterministic corpus at thread counts 1, 2, 4, 8 and 16 and compares stdout, stderr and
exit status byte for byte, with repeat runs and no allowlist (folds in #776). A divergence is a bug
in the pool, never an allowlist entry. Recommendation: build the matrix runner before the pool so it
first proves that thread count 1 equals today's sequential output.

- Decision: accepted as recommended (Antonio, 2026-11-17)

### D7: the interpreter is out of scope

`yan-interp` values are `Rc`-based and its VM is single-threaded, so a pool there needs a `Send`
value path. That is a separate RFC; until then `std.sched.pool` stays unsupported in the interpreter
and the matrix covers native only. Recommendation: do not weaken the interpreter's role as the
reference by running it on threads before its values are sound for it.

- Decision: accepted as recommended (Antonio, 2026-11-17)

### D8: arms that leave by `?`, `fail` or `return` run on the pool

Addendum of 2026-11-18 (gap 1 of #1632). The semantics are the ones already fixed for plain `par`:
the lowest-index branch that does not fall through decides the block, as under `sequential`. D8 says
how the pool realizes them so that stdout, stderr and exit status do not depend on the thread count.

1. Result. Among the arms that leave, the lowest index wins, whether it left by a typed failure, a
   `return` or a panic. A panic or exit in a higher arm is discarded: in source order that arm never
   ran. This replaces D3's panic-only ordering for the pool; a panic in arm 2 no longer ends the
   program when arm 0 left by `?`.
2. Payload. An arm that leaves stores the values of its `Return` in exit words of its own in the
   frame (per arm, so arms never share a word) and returns a nonzero exit code that names the return
   site. A fall-through returns 0. `PoolRun` reports the winning arm; the caller switches on the arm
   and the code, loads the exit words and returns them.
3. Drops. A name the arm binds is dropped by the arm on its exit path, as today. A name bound outside
   the arm belongs to the frame that returns: the arm does not drop it (a sibling may still read it),
   and the caller drops it once on the winning exit edge, as `par concurrent` does for the
   enclosing-frame drops of a leaving task. This reuses the deferred-drop path (`deferred`, `Unwind`)
   for plain `par`, so there is one representation of the rule.
4. Cancellation. Once an arm has left, arms not yet started are skipped, because in source order
   they would not run. Started arms run to completion and their output, results and exits are
   discarded; v1 has no polling point inside an arm, so an arm that does not end keeps the join
   waiting. Polling at loop back-edges is part of the fast stage.
   Addendum of 2026-12-31 (#5074): an arm that moves, drops or changes a value that a name outside
   the block owns waits, before it starts, for each arm before it that can leave, so the caller finds
   those values as the source order leaves them. What the arms before the winner assigned is loaded on
   its exit edge.
   Addendum of 2026-12-31 (#4828): a started arm stops too. An arm after one that can leave reads a
   word of the region on each edge back to the head of a loop and at the entry of a function that can
   call itself; the runtime sets the word when an arm before it leaves, and the arm then unwinds to
   its worker as a panic does. The functions such an arm reaches are copied for it with the word's
   address as a parameter, so no other call pays. Weighed: a check of thread-local state in every
   loop (each program pays), a signal that unwinds the worker wherever it is (the runtime may hold a
   lock there), and no check (an arm that never ends hangs the program, against 9.1). An arm that
   stops holds nothing outside the block: it is pool-safe, and by #5074 it changes what the caller
   keeps only once no arm before it can leave. A panic needs no check: the program ends from the
   joining thread once every arm before the panicking one has settled.
   Cost, by callgrind on 2026-12-31 at 2 workers: 36.0 instructions an iteration against 33.0 in a
   loop of one checked multiply, add and remainder, in an arm after one that can leave; none
   elsewhere.
5. Output. The hold of S1b applies: the output of arms up to and including the winner is written in
   arm order, later output is dropped.
6. Eligibility. D5 changes from "an exit other than reaching its end or a panic stays inline" to
   "an exit stays inline unless it is a `Return` of word values". Other exits, `par for` and nested
   `par` keep the inline path.
Recommendation: one rule for panic and exit (lowest index decides) and one drop path; both keep the
pool a pure optimisation of the source-order run, so the matrix compares byte for byte.

- Decision: pending the lead's merge of this addendum. It restates the accepted lowest-index failure
  rule (D3) for exits and fixes the drop and cancellation mechanics; it changes no accepted intent.

### D9: `pool(threads = n)` sets the width of its `with` scope

Addendum of 2026-11-30 (gap 4 of #1632). D2 names `pool(threads = n)` but std has only `pool()`,
and the runtime reads `YAN_THREADS` once for the process. Results never depend on the width (D2,
D6), so this decides only where the width comes from.

1. Signature. `pub def pool(threads: int = 0) -> Sched`. `0` means one per core, the hosted
   default; `threads < 0` is a `contract` panic at the call. `width()` of the handler returns the
   width it runs with.
2. Scope. The width belongs to the handler value, so `with sched = pool(threads = n)` sets it for
   the plain `par` blocks of that scope and of what it calls, and an inner `with` overrides an
   outer one, as for every capability (7.1). The process has no global width beyond the default.
3. Width 1. A `par` under `pool(threads = 1)` runs its arms inline, as under `YAN_THREADS=1` today.
4. Override. `YAN_THREADS`, when set, replaces every width for the run, bound or default. It is the
   operator's knob for the thread-count matrix (D6), which must force each count on programs that
   bind their own; since no result depends on the width, the override can change only speed.
5. Workers. A region runs on `min(width, arms)` workers, as it does on `threads()` now; the pool
   keeps no long-lived workers, so two scopes with different widths need no shared pool. (RFC 0278 D5 keeps them.)
6. Nesting and other handlers. A `par` inside a worker still runs inline (D1), whatever its
   scope's width. `sequential()`, `seeded`, `explore` and the evented handlers bound in a scope
   keep their own rules; only a bound or default `pool` reaches `PoolBegin`.

Recommendation: the width is a property of the `pool` handler value, scoped by `with` like every
other capability, with `YAN_THREADS` as a process override for testing. A process-only setting
would make a library's `with` silently ineffective, and an override that a binding can beat would
leave the matrix unable to force counts.

- Decision: accepted as recommended (Antonio, blanket acceptance, message
  cmsg_01SJnkFw57Nxa3jfs4D1y1QnE6i3xEV1qHNXp9rzcuJfgE, 2026-11-30); the spec text changes with the
  implementation PR, which the lead merges.

## Spec changes

6.7 (scheduling semantics) and 9.1 (`pool` row): state outlining, branch-order commit and
lowest-index failure. Diagnostics: one code for a branch refused under `pool` (D4, D5). D8 widens the pool-safe arm rule
to exits by `Return` and the join rule to the lowest-index exit; the row text changes with the
implementation PR. D9 changes the 9.1 `pool` row to `pool(threads = n)`, one per core by default,
with the width scoped by `with` and `YAN_THREADS` as a process override. Rows and
codes are numbered in the writing PR after acceptance.
