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

## Non-Claude follow-up

Run 2026-12-01, yan at 66eebd06, harness from main 1228406. Results: `bench/r567/results/s1-nonclaude/`
(`analysis.md` is `s1_analyze.py`'s output), cost ledger `ledger.jsonl`, pairing `bench/r567/paired.py`,
recurrence counts `bench/r567/s1_recur.py`. Issue for new classes: #2441.

### Models and limits

OpenRouter listed the flagship of each family (`/api/v1/models`, 2026-12-01). The session's OpenRouter
key had $0.03 left of its $100 limit, so every OpenRouter call to a priced model returned HTTP 402.
Only Fireworks was usable, and it serves the open-weight families alone. Four of the seven families
were run; three were not:

| family | id run (Fireworks) | OpenRouter list price, $/M in / out | note |
|---|---|---|---|
| Moonshot Kimi | `accounts/fireworks/models/kimi-k3p1-pro` | 0.253 / 8.8 | K3.1 Pro, flagship |
| Z.ai GLM | `accounts/fireworks/models/glm-5p3` | 0.0699 / 1.4 | GLM-5.3, flagship; thinking-only |
| Qwen | `accounts/fireworks/models/qwen4-max` | 1.425 / 4.275 | Qwen4 Max, flagship |
| DeepSeek | `accounts/fireworks/models/deepseek-v4p1-flash-1017` | 0.02 / 0.2 | the only current DeepSeek on Fireworks; a Flash model, not the Pro flagship (`deepseek/deepseek-v4-pro-0813`, 0.111 / 4.3) |
| OpenAI GPT | `openai/gpt-6.2-astra` (8 / 40) | | not run: HTTP 402 |
| Google Gemini | `google/gemini-4-carbon` (4 / 20); `gemini-4-neon` is newer, mid-priced (3 / 15) | | not run: HTTP 402 |
| xAI Grok | `x-ai/grok-4.7` (2 / 6) | | not run: HTTP 402 |

- Fireworks reports no cost, so the ledger prices tokens at the OpenRouter list prices above: an
  estimate, $9.42 in all (Qwen $3.24, GLM $4.53, Kimi $1.61, DeepSeek $0.04), against the $60 cap.
- Temperature 0.3 (`R567_TEMPERATURE`); the Claude runs used the CLI default. Fireworks runs send
  `reasoning_effort: none` (harness default), so Kimi, Qwen and DeepSeek ran without thinking. GLM-5.3
  rejects that setting, so it ran with thinking on (`R567_FW_THINK=1`, added to `model.py`). The
  Claude runs thought as the CLI defaults. Reasoning mode is therefore a second difference from the
  Claude baseline, and it is not controlled.
- GLM spent its 16,000-token cap on thinking in 40 calls; those replies are empty and count as
  failures (the S4 runs show the same, see the other study).
- One run per task and arm; hard suite once (36 tasks, `--tag hard-M-r1`), not twice as for Claude.

### Results

Gen suite (60 HumanEval and MBPP tasks, seed 7, 5 shots), pass@1 and after repair:

| model | py pass@1 | yag pass@1 | gap | py repaired | yag repaired | yag fail / py pass | py fail / yag pass | p (sign) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Kimi K3.1 Pro | 80% | 68% | -12 | 80% | 77% | 8 | 1 | 0.039 |
| GLM-5.3 | 82% | 72% | -10 | 83% | 88% | 10 | 4 | 0.18 |
| Qwen4 Max | 72% | 60% | -12 | 72% | 77% | 11 | 4 | 0.12 |
| DeepSeek V4.1 Flash | 73% | 48% | -25 | 72% | 68% | 15 | 0 | 0.0001 |
| pooled, four models | 77% | 62% | -15 | 77% | 78% | 44 | 9 | 1.2e-6 |
| Claude, four models | 91% | 90% | -1.6 | 91% | 90% | 8 | 4 | 0.39 |

- First draft: yag is behind Python in every model, and the pooled paired test is decisive (44 vs 9).
  The Claude result, no separable gap, does not carry over to these four models.
- After repair the gap closes (pooled 78% yag vs 77% py; paired 11 vs 11 discordant, p = 1). The yan
  checker's repair loop is what recovers it. This is consistent with the Claude result: the cost sits
  in first-draft errors that diagnostics fix.
- First drafts compile 93% to 98% in yag, as for Claude; the loss is wrong answers after compiling
  (90 first drafts compiled but failed hidden tests, against 14 or fewer in any other bucket) and
  type errors, not syntax the models cannot write.
- Hard suite, pass@1 / after repair, four-model mean: py 90 / 96, yag 77 / 90, yn 79 / 89. Claude
  was 94 / 96, 96 / 100, 97 / 100. On yan-specific tasks the open-weight models do worse in yan than
  in Python at first draft, which Claude did not (DeepSeek: py 100, yag 78, yn 61; Kimi, with yn 92
  against py 83, is the exception). Per model and arm is in `analysis.md`.

Diagnostics in failed rounds, yan arms (257 in all, against Claude's 71): types 30% (E201, 72), syntax
18% (E100, 35), agent rules 14%, names and std API 14%, ownership 10%, contracts, failure handling and
effects 3% to 4% each. Types, not agent rules, are the top construct here; for Claude agent rules were
first because P006 and W806 dominated a small total.

### Recurrence of the Claude ranking

Task runs (of 528 yan task runs; regex over repair reports, `s1_recur.py`):

| class | issue | Kimi | GLM | Qwen | DeepSeek | all | Claude (of 816) |
|---|---|---:|---:|---:|---:|---:|---:|
| W806 on guards | #2421 | 4 | 2 | 2 | 3 | 11 | 8 |
| tuple and set built-ins | #2423 | 1 | 4 | 2 | 4 | 11 | 5 |
| bigint with int | #2425 | 2 | 1 | 7 | 3 | 13 | 2 |
| `match` in contracts | #2426 | 2 | 0 | 1 | 0 | 3 | 4 |
| empty literals | #2424 | 0 | 0 | 1 | 1 | 2 | 4 |
| `ex` failures | #2427 | 0 | 0 | 1 | 0 | 1 | about 5 rounds |
| `%` beside `//` | #2281 | 0 | 0 | 0 | 0 | 0 | 2 |

The regexes are coarse (the bigint and tuple/set rows count any report that mentions them). Read:

- W806, tuple/set built-ins and bigint recur and are all four models' problem, so the top of the
  ranking holds: #2421, #2423, #2425. Bigint rose from 2 runs to 13 and is the largest of the three
  here; it moves up (the E201 `z %` "`int` does not take a `bigint`" in hash-mixing tasks).
- `match` in contracts (#2426), empty literals (#2424), `ex` failures (#2427) and E101 (#2281) are rare
  here (0 to 3 runs); they stay low.
- New classes, filed as one issue, #2441: E403 on Python mutation habits (12 runs, all four models),
  E413 on `x = xs[i]` (7 runs, three models), `implies` written in a yag contract (4 runs, three
  models). E602 (recursion without `decreases`, 4 runs) and `old(p)` on a non-`var` parameter (3 runs)
  follow the spec and are not filed. Set literals, `>>=` and tuple-assignment targets are E017 and
  fall under #2423.
- Ranking holds for the Python-parity gaps; the share of ownership diagnostics is larger than
  Claude's (10% against 7%, with E403 and E413 the bulk), so "ownership costs nothing" is a Claude
  result and the primer may need a worked example for these models.

### What this changes

1. The recommendation to fix #2421, #2423, #2425, #2424 first stands; do #2425 ahead of #2424.
2. "No significant yag/py gap on generic tasks" holds for Claude only. For the four open-weight models
   yag is 15 points under Python at first draft (p < 1e-5) and level after repair. A yan feature that
   cuts first-draft failures is worth more than the Claude data alone suggested. Claim limited to
   these four models, one run each, thinking off for three of them.
3. GPT, Gemini and Grok are untested; rerun with `openrouter:` ids from the table once the key has
   credit.
