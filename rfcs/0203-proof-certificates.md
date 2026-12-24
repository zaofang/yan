# 0203: Proof certificates for check removal

- Status: accepted (2026-12-23, under #2437; decisions #4137)
- Research: [Certified removal of bounds, overflow and division
  checks](https://claude.ai/artifact/MXpzUZ9LsBUR7Qw5ZMMNXW) (#4116, 2026-12-23). Code read at main
  `5cdf7bf0`.
- Rows: none yet; they land with their conformance cases in the implementing PRs (case with row,
  #1025)

## Summary

8.5 says that anything proven is erased at every level except `checked-all`, and R340 says which
facts may remove a safety check. No pass removes one today: the 8.6 solver in
`yan-elab/src/bounds.rs` reports E501 and W820 and passes nothing on, and the Cranelift backend
emits every bounds, overflow and division guard. When removal lands, a bug in the solver, in
lowering or in a MIR pass becomes an out-of-bounds access instead of a panic. This RFC makes
removal certified: an untrusted prover on MIR writes a certificate of block invariants and
cutting-plane derivations, a small checker in its own crate replays it with no search, and the
backend omits a check only for a site named in the token that the checker alone can construct.
A refused certificate keeps every check of its function. `checked-all` never removes anything.

This is a "make it fast" feature. The checker, its refusals and the report of check sites are the
Right stage; omitting checks in the backend is the Fast stage, and it waits for Right to be green
(DL1).

## Evidence

- **Today's code.** Checks live inside MIR instructions: `RtFn::ListAt` (`yan-mir/src/lib.rs:721`),
  `ScalarOp::AddChecked`, `SubChecked`, `MulChecked`, `FloorDiv` and `Mod` (`lib.rs:87-91`). Native
  code guards them in `listat.rs:17-71` and `yan-cg-cranelift/src/lib.rs:4367-4460`. The solver is
  real-shadow Fourier-Motzkin over HIR (`bounds.rs:125-158`, called at `yan-elab/src/lower.rs:950`);
  a proven index yields no output. `yan-opt` is Core to Core and removes no check; R381 loop
  versioning is not implemented. The R605 deviation (FM, not Omega) is #3741.
- **Why certify.** V8 stopped removing `CheckBounds` on typer ranges in 2019 after typer bugs were
  exploited as out-of-bounds accesses. Alive2 (PLDI 2021) and Csmith (PLDI 2011) found many
  optimizer miscompilations in LLVM and GCC and none in CompCert's verified middle end.
- **Why this shape.** Touchstone (Necula and Lee, PLDI 1998) removed array bounds checks with loop
  invariants and proofs a small checker replays. Oracle-based checking (Necula and Rahul, POPL 2001)
  records only the checker's choices. CompCert validates untrusted oracles (Tristan and Leroy 2008,
  2009; Rideau and Leroy 2010), and Verasco checks Farkas certificates from an untrusted polyhedra
  library (Fouilhé, Monniaux and Périn, SAS 2013). VIPR (Cheung, Gleixner and Steffy, IPCO 2017)
  certifies integer infeasibility with combinations, Chvátal-Gomory rounding and splits, checked by
  a few hundred lines. Safe bounds-check annotations for Java (von Ronne et al. 2009) verify
  ahead-of-time BCE at load time.
- **Blood.** anomalyco/blood was not reachable from the research session, so its
  `compiler/prove/README.md` at `b834134` was read only through the 2026-12-23 study's summary: a
  certificate a separate small checker accepts, and a token without which the check is emitted.

## Decisions

Each item is decided under standing acceptance (#2437) with the evidence above and in the study,
recorded in #4137.

### D1: the checker runs on MIR in backend form

Options: (a) on HIR or Core beside the solver, which catches solver bugs only; (b) on MIR after
the task transform and devirtualization, immediately before code generation; (c) on CLIF or
machine code, in the manner of Cranelift's proof-carrying-code facts or VeriWasm.

Recommendation: (b). It covers the solver, elaboration, `yan-opt`, MIR lowering and every MIR
pass, which is the whole of what #4116 names. (c) ties the checker to one backend and would be
redone for LLVM (#372); it can complement (b) later. The backend itself stays trusted, as it is
for every other instruction.

- Decision: (b), accepted (#4137).

### D2: a certificate is block invariants plus derivations, and the checker never searches

Options: (a) invariants at block entries plus a derivation for each implication the checker
generates; (b) invariants only, with the checker re-deciding each implication by its own FM or
Omega procedure; (c) no certificate, the checker rerunning an analysis; (d) difference constraints
only, checked by Bellman-Ford as in ABCD (Bodík, Gupta and Sarkar, PLDI 2000).

Recommendation: (a). Per function the certificate holds a set of linear facts at the entry of each
block that needs one (an absent block holds `true`), and one derivation for each conclusion of each
edge's verification condition and for each discharged site. The checker generates the verification
conditions itself from MIR (D4) and only replays derivations. (b) and (c) make the checker a second
solver with its own budgets and order rules, so the trusted base does not shrink. (d) cannot state
`s + k - 1 < len(xs)` from `bench/s5/programs/iter/idx.yn` or the sums in `bench/programs/sieve`.

- Decision: (a), accepted (#4137).

### D3: the derivation rules

A derivation proves that a conclusion `c >= 0` follows from hypotheses by refuting the hypotheses
together with `-c - 1 >= 0`. Hypotheses are numbered from: the source block's invariant, the
edge's branch condition, the facts of the instructions on the path (D4), the range of each integer
local's type, `len(l) >= 0`, and the negated conclusion. The rules:

1. **Combine:** a nonnegative integer combination of inequalities and an integer combination of
   equalities.
2. **Round:** divide by the gcd of the coefficients, rounding the constant down (Chvátal-Gomory).
3. **Split:** for an expression `t` and constant `c`, one sub-derivation under `t <= c` and one
   under `t >= c + 1`.
4. **Close:** a derived constraint with no terms and a negative constant.

Arithmetic is exact in i128; an overflow refuses the derivation. Every step the R605 Omega test
takes maps to these rules: equality elimination and real shadows are combinations, and each
dark-shadow splinter is a split whose far branch the dark-shadow combination refutes. Today's FM
code (#3741) maps onto rules 1, 2 and 4 alone.

Options weighed: Alethe as a whole (R608) is far larger than the fragment needs; its
`la_generic` rule is rule 1. Truss's form (#2643) is rule 1 with i128 overflow rejection, without
rounding or splits, so it cannot certify every integer refutation.

- Decision: rules 1 to 4, accepted (#4137).

### D4: the instruction model is exact for few instructions and unknown for the rest

The checker processes a block's instructions in order, giving each assigned local a new version.
It models exactly:

- `Copy` of an integer constant or local; `Scalar` of `AddChecked`, `SubChecked`, `MulChecked` by
  a constant, and of `FloorDiv` and `Mod` by a constant `c > 0` with `x = c*q + r`, `0 <= r < c`
  (R605); comparisons whose boolean result a `Branch` in the same block tests, with no assignment to
  their operands in between; `Switch` on a local.
- After a kept or discharged checked operation, its result is in its type's range; after `ListAt`,
  `0 <= i < len(l)`. Both hold whether the check runs or was proven.
- `ListLen` gives `dst = len(l)`, `ListNew` gives `len(dst) = 0`, and `ListPush(l)` gives
  `len(l)` one more than before.

Every other instruction gives its destinations unknown values. A push, call, indirect call,
runtime call outside the modelled set, `Suspend`, atomic, or store whose pointer is not defined by
`ListAt` or `ListData` on every path, makes every other list length unknown. A function with a
store through any other raw pointer gets no certificate. Pinned locals become unknown at every call
and store.

R340 then holds by construction: a contract the mode does not check is not lowered into MIR, so no
fact can come from it, and a checked `requires` is a branch to a panic the checker sees as an
ordinary edge.

- Decision: this model, accepted (#4137).
- Amendment (2026-12-24, #4212, under #2437): `ListPush(l)` adds one to `len(l)` only where the
  block shows the list has element slots (`ListNew` or `ListAt` on it with a constant `words >= 1`),
  and otherwise makes `len(l)` unknown; only those `ListAt` instructions are bounds sites. A list
  whose elements take no slots stays at length 0 after a push (`yan_rt_list_len` divides by
  `words`), so the unamended rule could prove a false length.

### D5: the sites a certificate can discharge

| Site | What a discharge removes | What stays |
| --- | --- | --- |
| `ListAt` | the `i < len / words` compare | the arms branch (`listat.rs:28-33`) and the call for elements of no slots |
| `AddChecked`, `SubChecked`, `MulChecked` | the overflow or range guard | the operation |
| `FloorDiv`, `Mod` | the `y != 0` guard and, separately, the `x == MIN and y == -1` guard | the `-1` divisor select |

Exclusivity, refinement and niche checks (also named in R340), string index checks and map key
checks are left to later RFCs; their facts are not in the 8.6 linear fragment or need a heap model.

- Decision: the three rows, accepted (#4137).

### D6: no bypass, by types

1. A new crate holds the checker. Its output `Discharged<'p>` has private fields and no `Default`,
   `Deserialize` or public constructor, and it borrows the `Program` it checked, so the MIR cannot
   change between checking and code generation.
2. The only constructor is the check function, given the program, the certificate and the build
   mode. Under `CheckedAll` it returns an empty token without reading the certificate.
3. The Cranelift entry points take the token and query it per site; a site it does not name keeps
   its check. MIR gets no unchecked instruction, so neither a pass nor the MIR text parser can
   write one.
4. No flag, environment variable or test hook removes a check without the checker. A switch that
   turns the prover off is allowed, since it can only keep checks.

Options weighed: an unchecked MIR opcode with a validator rule, which leaves every pass and the
parser able to bypass it; a runtime assertion that the checker ran, which fails at run time
instead of at compile time.

- Decision: 1 to 4, accepted (#4137).

### D7: a refusal keeps every check of the function and is loud in CI

Options: refuse only the derivation that failed; refuse the function's whole certificate; fail the
build.

Recommendation: refuse the whole function. An invariant whose edge fails taints every site that
depends on it, and tracking that dependency is more trusted code. A refusal is a prover or lowering
bug, never the user's: the build succeeds with the checks kept, the refusal appears in the report
of D8, and CI fails when any in-tree program (conformance, bench, examples, difftest programs) has
one (DL7).

- Decision: whole function, accepted (#4137).

### D8: `yan build --emit checks` lists every check site

Options: no report; a debug log; a canonical listing beside `--emit mir` (18, R1326).

Recommendation: `yan build --emit checks` writes, per function, each bounds, overflow and division
site with its source line and whether it is kept, removed, or kept after a refusal. Go's
`-d=ssa/check_bce` and LLVM's optimization remarks serve the same purpose. It makes removal
observable to a conformance case, which a toolchain row in 18 needs (case with row), and gives the
acceptance a figure to point at.

- Decision: `--emit checks`, accepted (#4137).

### D9: the prover is an untrusted MIR pass sharing the 8.6 solver code

Options: (a) carry the HIR solver's results down through Core and MIR, mapping source names to
locals; (b) a MIR pass that computes linear facts on MIR with R763-style candidate invariants at
loop heads and logs each refutation as a D3 derivation.

Recommendation: (b). The name mapping in (a) is itself code that would have to be right, and (b)
also serves programs written in Yan Core text, such as `bench/programs/sieve/main.yir`, which never
pass through the HIR solver. The pass uses the linear-fact type and decision code of the single
solver crate that #3741 produces (DL6: one representation of a linear fact), with proof logging
added there. It runs only in `unchecked-proven`, only in functions with a check site in a loop,
under per-goal and per-function budgets, and emits only the facts some discharged site depends on.
R345 diagnostics stay with the normative solver and do not change. The prover may remove a check
that R345 leaves undecided, as R340 permits facts derived from the code; R381's unchecked loop copy,
when it lands, is certified the same way.

- Decision: (b), accepted (#4137).

### D10: one replayer, a canonical text form, no cache yet

Certificates are made and consumed in one build. The checker crate defines a canonical text form,
with a parser and printer, for tests, forged-certificate cases and debugging. Nothing is cached on
disk in this RFC. The derivation rules of D3 are offered to #2643 as the 8.6-fragment form of R608,
so `yan check` and the backend replay with one checker; the package-level file and its cache key
stay #2643's.

- Decision: in-memory with a canonical text form, accepted (#4137).

### D11: stages, measurements and the default

Working: the prover and checker run on real programs at `--level release`, removal is off, and
`--emit checks` lists each site as removable or kept; interpreter and native outputs attached.

Right: one refusal test per D3 rule and per D4 instruction (forged and altered certificates,
including a coefficient changed by one, a dropped hypothesis, a split with a missing branch, an
invariant on the wrong block, and i128 overflow); every proof the solver finds on
`conformance/solver/` logged and accepted; the conformance case for the D8 row; `tools/difftest.py`
gains a `--level` option and is clean at `check` and `release`.

Fast: the backend honours the token. `bench/callgrind.py` gains a native `release` executor, and
the figure for `sieve` and `s5/iter/idx` is recorded against the committed baseline. Compile cost
is callgrind Ir of `yan build --level release` on the `bench/s3` program at 8x50, measured with
the prover on and off. The prover becomes the default when that cost rises by at most 3 percent;
otherwise it stays off with a dated issue. This criterion is fixed now, before any measurement.

- Decision: as above, accepted (#4137).

## Acceptance

From #4116:

1. A loop over a list with a proven index runs without the check in `release`, with the callgrind
   figure recorded (`sieve`; D11).
2. A forged or altered certificate is refused, and the check stays (D7, D11 Right).
3. The differential run is clean in both build modes (D11 Right).
4. Compile time is measured on `bench/s3` before the pass is on by default (D11 Fast).

## Spec changes

Rows and their cases land with the implementing PRs.

- 8.5, Trusted facts: in `unchecked-proven` a bounds, overflow or division check is removed only
  for a site a certificate checker accepts (D2, D3, D6); a refused certificate keeps every check of
  its function (D7). `checked-all` removes none.
- 18, `yan build`: `--emit checks` (D8).
- 22, implementation plan: the prover and checker crates and their place after the task transform
  (D1, D9).

## Implementation slices

Filed under M2a with `Depends on` lines:

1. #4138: Proof logging in the shared 8.6 solver (depends on #3741).
2. #4139: Checker crate: certificate types, text form, VC generation per D4, replay per D3, token
   per D6, with refusal tests.
3. #4140: MIR prover pass (D9) and `--emit checks` (D8) with its row and case.
4. #4141: `tools/difftest.py --level` and the release executor in `bench/callgrind.py`.
5. #4142: Backend: Cranelift entry points take the token; omit the D5 guards; callgrind figure.
6. #4143: Compile-cost measurement on `bench/s3` and the default decision (D11).

## Open questions

1. Whether exclusivity under `Suspend` lets the checker keep list lengths across a suspension;
   D4 treats it as a call until a heap or task model says otherwise.
2. Whether the Omega splinter translation of D3 holds for every R605 refutation; it is argued, and
   slice 1 tests it on `conformance/solver/` once #3741 lands.
3. Whether Cranelift's proof-carrying-code facts can express a list length held in memory, which
   would let a later RFC check the backend's output too.
