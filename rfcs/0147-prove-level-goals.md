# 0147: The goals of the `prove` level

- Status: accepted
- Research: #2334
- Rows: R1277

## Summary

Section 8.5 names a `prove` level whose contracts are discharged statically and fall back to a runtime check with W420, or E603 in a module marked @@prove. It does not say where the goals sit, what facts they are decided under, or which prover decides them before the SMT client of 8.7 exists (M4). Nothing raised either code. This RFC fixes the goal sites and makes the always-on solver of 8.6 the first prover, so the level means something today and 8.7 only ever proves more.

## Decisions

### D1: where the level applies

Recommended: a module marked @@prove, and every module of the build under `--level prove`. A goal that is not proven is E603 in a marked module and W420 elsewhere. Alternative: `--level prove` makes every unproven goal E603; rejected, because 8.5 reserves the error for marked modules. `@prove` on one function or method is left to its own RFC (#2334 steps 2 and 3).

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1277

### D2: goal sites and facts

Recommended: each `requires` of a function of the module is a goal at each call of it by name in the module, with the arguments in place of the parameters; each `ensures` is a goal at each `return`, and at the end of a body that can reach it, with `out` the returned value and `old(p)` the parameter on entry. The facts are those of R345 plus the function's own `requires` and, after `x = g(...)`, the `ensures` of the module function `g`. An `unsafe fn`'s `requires` is no goal: it has no runtime check to fall back to (R1014). Alternative: prove a `requires` once at the callee's entry; rejected, because only the caller knows the arguments.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1277

### D3: the prover

Recommended: a goal is proven when step 3 of R345 proves it, with no external solver. Any other goal, a written loop `invariant` and a `decreases` clause among them, is left to 8.7 and is not proven until it does so. A refuted goal is reported as not proven; the counterexample is V401's, with 8.7. Alternative: wait for the SMT client; rejected, because the level and both codes would stay dead until M4, and the solver of 8.6 is deterministic and already required.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1277

## Spec changes

8.5 (one paragraph after the trusted facts), and three conformance cases: goals the solver proves, E603 and W420.
