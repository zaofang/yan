# 0178: W806 on guards against failing checks

- Status: accepted
- Research: the R567 live rerun of #3182 (main 9a2b141, 2026-12-09) and its first drafts, read in #3204
- Rows: R1431, R1432
- Decision: #3318

## Summary

RFC 0091 keeps W806 on an `if` branch only when the function's `ex` lines stop holding with the
condition replaced by `False` (R1096). The rerun counts a panic in the body as no result, so the
warning stays, and in the spec gate an unconfirmed W806 is an error. The commonest guard, one that
keeps the body away from a division by zero or an index out of range, is exactly the case where
removing it panics. This RFC counts such a branch as a validity guard, and stops an example that
is false with the branch too from confirming the warning.

## Evidence

The first drafts of the R567 live rerun carry 14 W806 warnings on `if` branches. Rerunning each
draft with the flagged condition replaced by `False`:

- 8 stop at a safety check of the body: `bounds` in mbpp_231 (3 models) and mbpp_524 (3 models),
  `div_zero` in hard/safe_div (2 models). Each branch is the base case or guard a human writes
  (`if b == 0: fail`, `if n == 0: return 0` before `tri[0]`).
- 2 more (mbpp_231 by dsflash and qwen) were confirmed by an `ex` line that is false with the branch
  in place too: a wrong example (`== 16` for a triangle whose best path is 15) and one that breaks
  the draft's own `post`. The branch has no bearing on either.
- 1 is redundant on main already (HumanEval_124 by kimi), 3 are in drafts that do not compile for
  other reasons, and 1 is a real special case of an example (`if n == 2: return False` in mbpp_3
  by gem, whose loop gets 2 wrong without it).

With both changes, 4 of the 14 remain: the mbpp_3 branch and the 3 that cannot be rerun.

## Prior art

- **RFC 0091 D1** settled that a branch is a special case only when it is the example's only source
  of its result, and rejected exempting empty values.
- **Validity guards.** Defensive checks before a partial operation (a divisor, an index, a key) are
  the standard way to keep a total function's body inside the operation's domain; SEI CERT C rule
  INT33-C asks for the divisor check before the division.

## Decisions

### D1: a branch that keeps the body away from a failing check is a guard

When the rerun without the branch stops at a safety check the language makes on an operation, a
panic of kind `overflow`, `div_zero`, `bounds`, `shape`, `value`, `conversion` or `contract` (8.3),
the branch counts as a validity guard, not as a special case. An `assert` the body states itself
still proves nothing either way: counting it would let `if n == 7: return 42` pass with an
`assert False` after it. Budget stops and unsupported constructs keep the warning.

Options: (a) count those panic kinds as a guard; (b) count every panic, `assert` included; (c) keep
the rule and rely on the model to rewrite the guard. (b) opens the `assert False` escape above. (c)
costs a repair round on the most common correct code in the corpus. A body that crashes on every
non-example input could still hide behind a guard under (a), but its hidden tests fail, and the
warning exists to stop example lookups, not wrong bodies.

Chosen: (a).

### D2: an example false with the branch too confirms nothing

The rerun confirms the warning only with an example that holds with the branch in place and fails
without it. An example that does not hold either way, false or stopped, is skipped; its failure is
reported by `yan test`.

Options: (a) rerun the written function for an example that fails without the branch; (b) keep
confirming on any failure. (b) reports a special case that is not there and hides the real problem,
the wrong example. (a) costs one extra run of that one example.

Chosen: (a).

## Spec changes

21.1, the W806 sentence of the spec freeze paragraph: R1431 and R1432.
