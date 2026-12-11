# 0184: W806 waits while the module has errors

- Status: accepted
- Research: the R567 live rerun of #3182 (main 9a2b141, 2026-12-09), read in #3204
- Rows: R1447
- Decision: #3385

## Summary

W806 on an `if` branch stands only when the function's `ex` lines stop holding with the condition
replaced by `False` (R1096, R1431, R1432). That rerun needs the module to compile. When it has
errors of its own, the rerun cannot load, the warning is kept unconfirmed, and in a repair round
it sits beside the real errors as if it were one of them. This RFC holds an unconfirmed branch
warning back while the module has errors; it is judged by the rerun once the module compiles.

## Evidence

The 525 first drafts of the R567 live rerun, checked on main 1d928ee (2026-12-11), carry 6 W806 warnings on
`if` branches.

- 5 are in drafts with other errors, so the rerun cannot run. Fixing only those other errors in
  each draft, and changing nothing near the branch, lets the rerun judge it. For 4 (HumanEval_124
  by glm, kimi and qwen; hard/isqrt_contract by qwen) every `ex` then holds without the branch, so
  the warning is dropped as redundant. For 1 (mbpp_638 by dsflash, `if v == 0: return t`) the rerun
  confirms it.
- 1 is in a draft that compiles (mbpp_3 by gem, `if n == 2`), and the rerun confirms it.

So 4 of the 5 warnings shown in a module with errors were false, and the one real one is still
reported, one repair round later, once its module compiles.

## Prior art

- **RFC 0091 D1 and RFC 0178** settled that a branch warning stands only on the rerun's evidence.
- **Follow-on diagnostics.** rustc marks a body with type errors as tainted and holds back the
  borrow checker's and lints' reports on it, since an analysis of code that does not compile
  reports on a program the author did not write.

## Decisions

### D1: an unconfirmed branch W806 waits until the module compiles

While the module has an error, a W806 warning on an `if` branch that the rerun could not judge is
not reported. A warning the rerun confirmed, or one on a lookup keyed by `ex` inputs (the static
rule of R1096), is reported as before. Once the module compiles the rerun runs, and the warning is
reported or dropped on its result.

Options: (a) hold the unconfirmed warning while the module has errors; (b) keep reporting it, as
now; (c) report it with a note that it was not confirmed. (b) put a false warning in front of the
model in 4 of the 5 corpus cases, inviting it to rewrite a correct guard. (c) still costs that
attention, and the note is a second representation of the rerun's result. (a) delays a real
special case in a module that does not compile by one repair round; the module is already failing
the spec gate on its own errors, so nothing that should block passes.

Chosen: (a).

## Spec changes

21.1, the W806 sentence of the spec freeze paragraph: R1447.
