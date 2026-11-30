# R567 constrained-decoding probe, #1914 (2026-11-28)

Model `accounts/fireworks/models/deepseek-v4p1-flash` on Fireworks (`fireworks:` in `model.py`), reasoning off,
humaneval+mbpp, 50 tasks, seed 1, 5 shot, main at the commit before this PR. Spend $4.52 of $12.

| arm | decoding | pass@1 | after repair |
|---|---|---|---|
| yag | free | 27/50 | 36/50 |
| py | free | 37/50 | 37/50 |
| yag | grammar | 0/49 | 0/49 |

Grammar arm is degenerate: Fireworks enforces the GBNF, but the lexical mask lets a model leave code through
names and comments. `grammar-experiments.diff` (word-boundary `sp1`, one item required, bounded newlines)
did not fix it and is unvalidated. Blocked on a layout-aware engine over `yag.lark`.

Files: `runs.tar.gz` (per-task records), `*-summary.json`, `ledger.jsonl`, `grammar-experiments.diff`.
