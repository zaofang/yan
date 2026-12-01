# Where models fail when writing yan (S1)

Study S1, 2026-12-01. yan at main 66eebd06. Harness `bench/r567` (schema 1); run records kept in the project files (6.6 MB, not committed); classifier `bench/r567/s1_analyze.py` (constructs by
catalogue section, with overrides listed below).

## Question

Which yan surface features cost current models the most when they write Yan Agent (`.yag`) and full
yan (`.yn`), and which should be simplified first?

## Method

- Models: Claude Haiku 5.5, Sonnet 5.5, Opus 5.5, Fable 5.2. Only Claude models: other vendors needed
  paid accounts, which wait for the lead. This is the study's main limit.
- Suites:
  - hard: 36 yan-specific tasks (ownership, failure, safety, concurrency, determinism, numbers, bits,
    patterns), each in three arms (py, yag, yn), two repeats: 72 runs per model and arm.
  - gen: 60 HumanEval and MBPP tasks, yag and py arms, one run.
- Each run: the model writes the file from the task and the yan primer, the checker and tests run,
  and the model gets up to 8 repair rounds with the diagnostics. Hidden tests score the first draft
  (pass@1) and the final file (after repair).
- Construct of a diagnostic: catalogue section (13 to 16 syntax, 4 to 6 ownership, 7 and 9 effects,
  8 contracts, 3 and 10 types, 11 numbers, 17 names and std API, 18 and 21 agent rules), with E200 and
  E203 as names and std API, E315 as failure handling, E101 and E110 as syntax, W806 as agent rules.
  P003 ("the patch introduces N errors") is a wrapper and is skipped. Counts are distinct codes per
  failed round.

## Results

Pass rates, pooled over models:

| suite | arm | pass@1 | after repair |
|---|---|---:|---:|
| hard | py | 93.8% | 95.8% |
| hard | yag | 96.2% | 99.7% |
| hard | yn | 96.9% | 99.7% |
| gen | py | 91.2% | 90.8% |
| gen | yag | 89.6% | 90.0% |

- On yan-specific tasks, yan does at least as well as Python, and repair takes it to 99.7%.
- On generic tasks, yag is 1.6 points under Python at pass@1. Paired by task: yag fails where py passes
  on 8 task runs, the reverse on 4. A sign test does not separate them (p = 0.39).
- The gap sits in the weakest model: Haiku 5.5 gen yag 75% against py 82%. Fable 5.2 and Opus 5.5 do
  better in yag than in py on gen (97% vs 95%, 95% vs 93%).
- First drafts compile 94% to 100% of the time in every yan arm.
- The hard suite is near saturation for these models; it separates languages less than the gen suite.

Diagnostics in failed rounds, yan arms (71 in all):

| construct | diagnostics | share | in first round | task runs hit |
|---|---:|---:|---:|---:|
| agent rules | 23 | 32% | 1 | 16 |
| types | 15 | 21% | 7 | 14 |
| names and std API | 13 | 18% | 6 | 13 |
| syntax | 12 | 17% | 8 | 12 |
| ownership | 5 | 7% | 0 | 4 |
| failure handling | 2 | 3% | 0 | 2 |
| contracts | 1 | 1% | 0 | 1 |
| effects, patterns, numbers | 0 | 0% | 0 | 0 |

Top codes: W806 11, E200 11, P006 10, E201 10, E100 8, E241 4, E401 3, E101 2, E315 2, E413 2, E203 2.

What the codes are, read from the rounds:

- Agent rules are a third of all diagnostics but almost none are language errors. P006 (10) is every
  model editing a frozen test in MBPP 46, a task protocol issue. W806 (11) is a false positive: it
  fires on protective guards (`if b == 0: fail DivZero` in `safe_div`, 6 of 6 runs; MBPP 121 and 286),
  and models then obfuscate a correct guard to silence it.
- Types and names are mostly Python built-ins yan lacks on tuples and sets (`x in t`, `len(t)`, set
  literals, set `^`, `int(b)`, two-argument `min`), an empty literal that needs an annotation even
  where the parameter type fixes it, and `bigint * int`.
- Syntax is `match` written inside a contract expression (E100, 4 runs), and `%` beside `//`
  needing parentheses (E101).
- Ownership, effects and contracts, yan's own semantics, cost almost nothing: 8 diagnostics, none in a
  first draft. The models learn them from the primer.
- First-draft garbage: Haiku and Sonnet once each wrote prose or markdown into the file (MBPP 1).

## Ranking: what to simplify, with cost

Cost is failed rounds the feature caused across the 816 yan task runs (576 hard, 240 gen).

1. W806 on protective guards: 11 diagnostics, 8 task runs, and correct code made worse. Narrow the
   lint to branches that return a literal answer for a literal `ex` input; never fire on a branch that
   fails. Issue #2421.
2. Python built-ins on tuples and sets: about 19 diagnostics, 5 task runs; one run spent 8 rounds.
   Implement them with Python's meaning (law 10), or give each a specific diagnostic with a fix.
   Issue #2423.
3. Expected failures in `ex`: about 5 rounds. Models write `Err(E)` or a bare `E`; diagnose with the
   `== fail E` form and an auto fix. Issue #2427.
4. Empty literal annotation: 4 runs, every model, on one line Python and mypy accept. Check call
   arguments against the parameter type first. Issue #2424.
5. `match` in expression position: 4 runs. Point to `x is Variant(...)`. Issue #2426.
6. `bigint` with `int`: 2 runs. Widen `int` to `bigint`. Issue #2425.
7. `%` with `//` parentheses (E101): 2 runs. Accept Python's precedence for the multiplicative family.
   Comment on #2281.
8. Smaller: `starts_with` vs Python's `startswith` (E203, 3), `implies` in yn contracts (2), E315 in yn
   (2), `int | None` not `Ord` in a `post` (2), W831 reading `[level]` in a docstring as a link (1).
   These are below the threshold for their own issues; #1543 (Python-fidelity names) covers the first.

Not to simplify: ownership, effects and contracts. They cost under 2% of rounds and nothing at first
draft; the data gives no case for weakening them.

## Recommendations

1. Fix the lint and the four Python-parity gaps first (#2421, #2423, #2424, #2425): together they are
   about 60% of all yan diagnostics outside the task-protocol P006, and each is a checker change with
   no spec risk beyond law 10.
2. Turn the two diagnostic gaps (#2426, #2427) into targeted messages with fixes.
3. Repeat the gen suite with non-Claude models once accounts exist, and add a harder generic suite
   (the hard suite no longer separates these models). The harness takes a model list; S4 reuses it.

## Issues filed

#2421, #2423, #2424, #2425, #2426, #2427; comment on #2281.
