# 0193: Pcg64Dxsm splits by task path

- Status: accepted
- Research: the spec text and probes below, on main b1c39c8c, 2026-12-12 (#3529); decision #3529
- Rows: R1451

## Summary

Section 17.3 (R685) says a `par` branch "gets the same algorithm seeded with" the split seed, and
6.5 (R1088) splits a `rand` handler per pool arm the same way. Sections 11.1 (R377) and 7.1 say
instead that `seeded(seed, Pcg64Dxsm())` is not splittable and that using it in two branches is
E402. The code follows neither: `yan check` accepts the program, and at run time every `par` under a
Pcg64Dxsm handler stops with "cannot split (E402)", on both backends, even when no branch draws.
11.1 also writes the call `seeded(Pcg64Dxsm, seed)`, which is E201; the call is
`seeded(seed, Pcg64Dxsm())`. This RFC makes Pcg64Dxsm split as R685 already says, and fixes the call
in 11.1.

## Evidence

- Spec text on main b1c39c8c: 17.3 R685 ("its branch `k` ... gets the same algorithm seeded with
  `splitmix64(parent_seed ^ splitmix64((c << 32 | k) + 1))`"); 6.5 R1088 (a `rand` handler in scope
  is split per arm by R685); 11.1 R377 and the 7.1 table (not splittable, E402).
- Code on the same commit: `yan_rt::rand::Stream::branch` returns `None` for Pcg64Dxsm, the native
  runtime exits 101 and the interpreter reports "not supported yet" on it. No pass reports a
  compile-time E402 for it, and none could in general: the algorithm is a run-time value of the
  handler, not part of its type.
- NumPy, whose `PCG64DXSM` this generator is (R683), gives every bit generator, PCG64DXSM included,
  independent child streams by spawning new seeds (`SeedSequence.spawn`, `Generator.spawn`), not by
  refusing to split.
- Each branch seed differs by task path, and Pcg64Dxsm draws both its 128-bit state and its 128-bit
  increment from four SplitMix64 outputs of the seed (R683), so two branches run on different LCG
  streams of period 2^128. Overlap within a run's draws is negligible (estimate, as for ChaCha8
  branches today).

## Decisions

### D1: Pcg64Dxsm splits like ChaCha8

Options:

1. Keep R377: report E402 when two branches that may run at once use a Pcg64Dxsm handler. This needs
   the handler's algorithm at compile time, which a `with rand = seeded(seed, algorithm)` binding does
   not give, so it would be a run-time stop by another name, and it contradicts R685 and R1088.
2. Split by jump-ahead: branch `k` takes the parent stream advanced by a fixed jump times `k`. Nested
   splits and consecutive `par` blocks would need a jump schedule of their own, and branch streams
   would depend on the parent's position, unlike ChaCha8's.
3. Split by R685's seed: branch `k` is Pcg64Dxsm seeded with the split seed, exactly as ChaCha8.

Recommendation: 3. One split rule for both algorithms, already written in R685 and R1088, the same
values on every backend, and no run-time stop. A `par`, a pool arm and `rand.split(k)` all split a
Pcg64Dxsm handler this way.

- Decision: 3, under standing acceptance (#2437), 2026-12-12
- Row: R1451

### D2: the call in 11.1

11.1 writes `seeded(Pcg64Dxsm, seed)`. The handler is `seeded(seed: uint64, algorithm = ChaCha8())`
(17.3, 7.1), and `Pcg64Dxsm` is a constructor of `Algorithm`. 11.1 becomes
`seeded(seed, Pcg64Dxsm())`.

- Decision: as proposed, 2026-12-12
- Row: R1451

## Spec changes

- 7.1: the `rand` row says a Pcg64Dxsm handler splits the same way (R1451), not E402.
- 11.1: R377's Pcg64Dxsm sentence, with the call fixed (D2) and the split of D1.
- 17.3: R685 names both algorithms (R1451).
