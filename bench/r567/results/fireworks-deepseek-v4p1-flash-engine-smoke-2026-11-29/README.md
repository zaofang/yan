# R567 engine-constrained smoke run, #1954 (2026-11-29)

Model `accounts/fireworks/models/deepseek-v4p1-flash` on Fireworks, reasoning off, humaneval+mbpp,
the first 16 tasks of seed 1, 5 shot, `--arms yag --decoding engine`, main at 2d20402 plus this PR.
Spend $0.07 (list prices, `ledger.jsonl`). A smoke test, not the row 8 measurement: the 50-task arm
is not run.

The same 16 tasks in the 2026-11-28 runs (`../fireworks-deepseek-v4p1-flash-2026-11-28/`):

| decoding | pass@1 | after repair | own tests green |
|---|---|---|---|
| free (2026-11-28) | 11/16 | 13/16 | 16/16 |
| GBNF grammar (2026-11-28) | 0/16 | 0/16 | 0/16 |
| engine (this run) | 12/16 | 13/16 | 14/16 |

- Every reply is one fenced module that the engine accepts, so no reply left the language or ran
  to the token cap.
- The mask replaced 4 of 5,791 tokens in the 35 replies whose ledger rows count them (`finish:
  reply`; the first four tasks ran before that row existed). The model already writes layout-valid
  Yan Agent almost always, so at this size the engine arm and the free arm cannot be told apart.
- 48 completion streams and 44 prompt renders for 44 replies.

Files: `runs.tar.gz` (per-task records), `ledger.jsonl`.
