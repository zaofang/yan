# S4: Python syntax by version

Can models write the syntax that each Python floor (3.12 to 3.15) would admit? 36 tasks in nine
feature groups (`s4tasks.py`), two conditions (`plain`: target version only; `named`: the feature
named, no syntax shown), hidden tests under the group's CPython, and `feature.py`, which says from the
AST (3.15 parser) whether the first draft used the feature. One repair round.

```sh
uv python install 3.11 3.12 3.13 3.14 3.15
uv run python bench/s4/run.py OUT.jsonl claude:claude-sonnet-5-5,openrouter:VENDOR/MODEL 2 4
uv run python bench/s4/analyze.py OUT.jsonl
```

Reruns skip finished (model, condition, repeat, task) rows. OpenRouter calls log cost to
`$R567_LEDGER` and stop at `$R567_CAP_USD` (see `bench/r567/model.py`). `results-claude.jsonl`: four
Claude models, two repeats, 2026-12-01. Study: `docs/research/2026-12-01-python-floor.md`.

The `mutual` task's test builds `Author()` with no arguments; models that add a required `name`
fail it. Count it as wording, not syntax.
