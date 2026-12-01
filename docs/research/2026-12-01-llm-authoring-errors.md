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
(`analysis.md` is `s1_analyze.py`'s output over all seven models), cost ledger `ledger.jsonl`, pairing
`bench/r567/paired.py`, recurrence counts `bench/r567/s1_recur.py`. Issue for new classes: #2441.

### Models and limits

Flagship of each family from OpenRouter's `/api/v1/models` (2026-12-01). The first attempt had no
usable OpenRouter credit (HTTP 402), so the open-weight families ran first through Fireworks; the
three closed families ran after the key's limit was raised. Prices are OpenRouter list, $/M in / out.

| family | id run | price | route |
|---|---|---|---|
| OpenAI GPT | `openai/gpt-6.2-astra` | 8 / 40 | OpenRouter |
| Google Gemini | `google/gemini-4-carbon` (`gemini-4-neon` is newer but mid-priced, 3 / 15) | 4 / 20 | OpenRouter |
| xAI Grok | `x-ai/grok-4.7` | 2 / 6 | OpenRouter |
| Moonshot Kimi | `accounts/fireworks/models/kimi-k3p1-pro` (OpenRouter `moonshotai/kimi-k3.1-pro`) | 0.253 / 8.8 | Fireworks |
| Z.ai GLM | `accounts/fireworks/models/glm-5p3` (`z-ai/glm-5.3`) | 0.0699 / 1.4 | Fireworks |
| Qwen | `accounts/fireworks/models/qwen4-max` (`qwen/qwen4-max`) | 1.425 / 4.275 | Fireworks |
| DeepSeek | `accounts/fireworks/models/deepseek-v4p1-flash-1017` | 0.02 / 0.2 | Fireworks |

- DeepSeek on Fireworks is a Flash model, not the Pro flagship (`deepseek/deepseek-v4-pro-0813`, 0.111 /
  4.3), which was not run.
- Cost: $42.35 of the $60 cap. OpenRouter models report their cost: GPT $7.43, Gemini $13.59, Grok
  $11.91. Fireworks reports none, so Kimi $1.61, GLM $4.53, Qwen $3.24, DeepSeek $0.04 are estimates
  from the OpenRouter list prices.
- Temperature 0.3 (`R567_TEMPERATURE`); the Claude runs used the CLI default. OpenRouter models ran with
  each provider's default reasoning (all three reason). Fireworks runs send `reasoning_effort: none`
  (harness default): Kimi, Qwen and DeepSeek ran without thinking. GLM-5.3 rejects that setting, so it
  ran with thinking on (`R567_FW_THINK=1`, new in `model.py`) and spent its 16,000-token cap on thinking
  in 40 calls; those replies are empty and count as failures. Reasoning is therefore uncontrolled
  across models, as is the Claude runs' CLI default.
- One run per task and arm; hard suite once (36 tasks, `--tag hard-M-r1`), not twice as for Claude. Two
  calls failed on a malformed OpenRouter response (JSONDecodeError) and were rerun.

### Results

Gen suite (60 HumanEval and MBPP tasks, seed 7, 5 shots), pass@1 and after repair:

| model | py pass@1 | yag pass@1 | gap | py repaired | yag repaired | yag fail / py pass | py fail / yag pass | p (sign) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| GPT-6.2 Astra | 88% | 67% | -21 | 88% | 83% | 14 | 1 | 0.001 |
| Gemini 4 Carbon | 97% | 92% | -5 | 97% | 93% | 3 | 0 | 0.25 |
| Grok 4.7 | 87% | 77% | -10 | 87% | 77% | 6 | 0 | 0.031 |
| Kimi K3.1 Pro | 80% | 68% | -12 | 80% | 77% | 8 | 1 | 0.039 |
| GLM-5.3 | 82% | 72% | -10 | 83% | 88% | 10 | 4 | 0.18 |
| Qwen4 Max | 72% | 60% | -12 | 72% | 77% | 11 | 4 | 0.12 |
| DeepSeek V4.1 Flash | 73% | 48% | -25 | 72% | 68% | 15 | 0 | 0.0001 |
| pooled, closed three | 91% | 79% | -12 | 91% | 84% | 23 | 1 | 3.0e-6 |
| pooled, open four | 77% | 62% | -15 | 77% | 78% | 44 | 9 | 1.2e-6 |
| pooled, seven | 83% | 69% | -14 | 83% | 80% | 67 | 10 | 1.7e-11 |
| Claude, four models | 91% | 90% | -1.6 | 91% | 90% | 8 | 4 | 0.39 |

- First draft: yag is behind Python in all seven non-Claude models (never ahead), and pooled the gap is
  decisive. The Claude result, no separable gap, does not carry over to any other family tried. It is
  not a closed-vs-open effect: GPT and Grok show it too, and Gemini, the closest to Claude, still
  trails by 5 points with 3 discordant tasks against 0.
- After repair: the open four close the gap (pooled 78% yag vs 77% py; 11 vs 11 discordant). The closed
  three do not: yag 84% vs py 91%, 1 vs 9 discordant (p = 0.02); all seven pooled, 12 vs 20 (p = 0.22).
  GPT's yag arm went from 67% to 83% with repair, Grok's did not move (77% to 77%).
- First drafts compile 93% to 100% in yag (GPT 88%); the loss is wrong answers after compiling and
  type errors, not syntax the models cannot write.
- Hard suite, pass@1 / after repair, mean of the seven: py 92 / 96, yag 84 / 93, yn 84 / 93. Claude was
  94 / 96, 96 / 100, 97 / 100. Gemini is the only model better in yag (100 / 100) than in py (89 / 97).
  GPT 97 / 94 / 92, Grok 94 / 86 / 83, DeepSeek 100 / 78 / 61 (py / yag / yn). Per model and arm is in
  `analysis.md`.

Diagnostics in failed rounds, yan arms (329 in all, against Claude's 71): types 30% (E201), syntax 17%
(E100), agent rules 16%, names and std API 14%, ownership 10%, contracts, failure handling and effects
3% to 4% each. Types, not agent rules, are the top construct; for Claude agent rules were first
because P006 and W806 dominated a small total.

### Recurrence of the Claude ranking

Task runs (of 924 yan task runs; regex over repair reports, `s1_recur.py`):

| class | issue | GPT | Gem | Grok | Kimi | GLM | Qwen | DeepSeek | all | Claude (of 816) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| W806 on guards | #2421 | 0 | 2 | 1 | 4 | 2 | 2 | 3 | 14 | 8 |
| tuple and set built-ins | #2423 | 4 | 0 | 1 | 1 | 4 | 2 | 4 | 16 | 5 |
| bigint with int | #2425 | 5 | 0 | 0 | 2 | 1 | 7 | 3 | 18 | 2 |
| `match` in contracts | #2426 | 1 | 0 | 0 | 2 | 0 | 1 | 0 | 4 | 4 |
| empty literals | #2424 | 1 | 0 | 0 | 0 | 0 | 1 | 1 | 3 | 4 |
| `ex` failures | #2427 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 | about 5 rounds |
| `%` beside `//` | #2281 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 2 |

The regexes are coarse (the bigint and tuple/set rows count any report that mentions them). Read:

- W806, tuple/set built-ins and bigint recur across families, so the top of the ranking holds: #2421,
  #2423, #2425. Bigint rose from 2 runs to 18 and is the largest; it moves up.
- `match` in contracts (#2426), empty literals (#2424), `ex` failures (#2427) and E101 (#2281) stay
  rare (1 to 4 runs).
- New classes, filed as one issue, #2441: E403 on Python mutation habits (12 runs, four open models),
  E413 on `x = xs[i]` (11 runs, four models, GPT included), `implies` written in a yag contract (4
  runs, three models). E602 (recursion without `decreases`, 5 runs) and `old(p)` on a non-`var`
  parameter follow the spec and are not filed. Set literals, `>>=` and tuple-assignment targets are
  E017 and fall under #2423.
- Ownership diagnostics are 10% of the total against Claude's 7%, so "ownership costs nothing" is a
  Claude result; the primer may need a worked example for E403 and E413.

### What this changes

1. The recommendation to fix #2421, #2423, #2425, #2424 first stands; do #2425 ahead of #2424.
2. "No significant yag/py gap on generic tasks" holds for Claude only. For every other model tried, yag
   is 5 to 25 points under Python at first draft (seven models pooled, p < 1e-10), and repair closes
   it for the open models but not for GPT, Gemini or Grok. A feature that cuts first-draft failures is
   worth more than the Claude data suggested. Limits: one run per task, 60 tasks, reasoning mode
   uncontrolled, DeepSeek Flash rather than Pro.
