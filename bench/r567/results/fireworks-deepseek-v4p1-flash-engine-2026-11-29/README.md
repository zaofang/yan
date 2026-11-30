# R567 engine-constrained arm, #1954 (2026-11-29)

Model `accounts/fireworks/models/deepseek-v4p1-flash` on Fireworks, reasoning off, humaneval+mbpp,
50 tasks, seed 1, 5 shot, `--arms yag --decoding engine`, branch commit 1aac5f7 (main 2d20402 plus
PR #2022). Spend $0.67 at list prices (`ledger.jsonl`). The free and GBNF rows are the 2026-11-28
runs on the same tasks (`../fireworks-deepseek-v4p1-flash-2026-11-28/`).

| arm | decoding | pass@1 | after repair | own tests green | spec failed |
|---|---|---|---|---|---|
| yag | free | 27/50 | 36/50 | 49/50 | 0 |
| yag | GBNF grammar | 0/49 | 0/49 | 0/49 | 48 |
| yag | engine | 34/50 | 38/50 | 42/50 | 0 |

- First replies: nine tasks pass with the engine and not free, two the other way. One run per
  arm, at temperature 0.3, so part of the gap is sampling noise; no repeat was run.
- The mask replaced 41 tokens, in 23 of the 140 replies. A replaced token is one the model sampled
  outside the language.
- Runaway replies: eight replies, in four tasks (HumanEval_11, mbpp_10, mbpp_380, mbpp_865), ran to
  the 16,000-token cap, and they are most of the spend and of the 149,949 output tokens. In
  mbpp_865 the model wanted a comprehension with two `for` clauses (E107); the mask refused the
  second `for` and the model looped on `if False else [...]`, which is grammatical. Three of the
  four tasks went green on a later reply. This is the cost of a hard mask on a model that was not
  trained with it, and it is why own-tests-green is lower than free (#2021 item 10).
- A 16-task smoke run earlier the same day ($0.07) gave the same picture and is not kept.
- 181 completion streams and 140 prompt renders for 140 replies.

Files: `runs.tar.gz` (per-task records), `engine-summary.json` (`report.py`), `ledger.jsonl`.
