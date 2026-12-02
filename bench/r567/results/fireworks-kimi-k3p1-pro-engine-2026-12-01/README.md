# R567 second family, free and engine, #1954 row 8 (2026-12-01)

Model `accounts/fireworks/models/kimi-k3p1-pro` on Fireworks, reasoning off (`reasoning_effort:
none`), temperature 0.3, humaneval+mbpp, 50 tasks, seed 1, 5 shot, `--arms yag`, main 5c44344
(2026-12-01). Same tasks, seed and harness flags as the DeepSeek V4.1 Flash runs
(`../fireworks-deepseek-v4p1-flash-engine-2026-11-29/`); decision #2459. Spend $0.62 at list
prices ($0.253 in, $8.80 out per million tokens; Fireworks reports no cost), of which the 16-task
smoke run is $0.097: free $0.229, engine $0.294.

| model | arm | decoding | pass@1 | after repair | own tests green | spec failed |
|---|---|---|---|---|---|---|
| Kimi K3.1 Pro | yag | free | 29/50 | 33/50 | 45/50 | 0 |
| Kimi K3.1 Pro | yag | engine | 31/50 | 36/50 | 45/50 | 0 |
| DeepSeek V4.1 Flash | yag | free | 27/50 | 36/50 | 49/50 | 0 |
| DeepSeek V4.1 Flash | yag | engine | 34/50 | 38/50 | 42/50 | 0 |

The Kimi engine row is out of 50 tasks. One task, mbpp_671, has no record: the engine run failed
there (below) and counts as not passed in every figure. `engine-summary.json` (`report.py`) covers
the 49 recorded tasks, so it says 49.

Paired, engine against free, same tasks, exact two-sided sign test (`paired_free_vs_engine.py`):

| model | measure | both | engine only | free only | neither | p |
|---|---|---|---|---|---|---|
| Kimi K3.1 Pro | pass@1 | 28 | 3 | 1 | 18 | 0.625 |
| Kimi K3.1 Pro | after repair | 32 | 4 | 1 | 13 | 0.375 |
| DeepSeek V4.1 Flash | pass@1 | 25 | 9 | 2 | 14 | 0.065 |
| DeepSeek V4.1 Flash | after repair | 34 | 4 | 2 | 10 | 0.688 |

One run per arm, so part of every gap is sampling noise; no repeat was run.

## Model choice

The brief's order is GLM 5.3, Kimi K3.1 Pro, Qwen 4 Max, first one that works with the engine.

- GLM 5.3: fails. It is thinking-only; Fireworks answers 400 to `reasoning_effort: none`. Its
  tokenizer.json is fetchable and `constrain.py check` passes (1,375 tokens, 51.6 ms per mask).
- Kimi K3.1 Pro: used. Reasoning off works and the chat endpoint returns `prompt_token_ids`. The
  Hugging Face repo ships `tiktoken.model` and no `tokenizer.json`; see the next section.
- Qwen 4 Max: not reached; its weights are not public, so no tokenizer file exists.

## Tokenizer

`tiktoken_to_json.py` builds a byte-level `tokenizer.json` from `moonshotai/Kimi-K3.1-Pro`
`tiktoken.model`, `tokenizer_config.json` (16 special tokens) and the split regex of
`tokenization_kimi.py` (`kimi-split-pattern.txt`). Every split of a token into two vocabulary entries
is a merge, in rank order. Checked against Fireworks' own rendering (`tokenizer_verify.py`): three
prompts, including a 3,000-character primer excerpt and one with `"""` followed by three newlines,
give identical ids (126, 58 and 873 tokens). A first version that kept one split per token differed
on `"""\n\n\n`, which is why all splits are kept.

`constrain.py check` on it: 15 files, 1,380 tokens, every next token inside its mask; 46,922 of
163,584 ids allowed on average; 50.4 ms per mask on average, 154 ms worst. The tokenizer is used for
this check only; at run time the engine reads token bytes from the completions stream.

## Engine

- First replies of tasks that pass with the engine and not free: 3; the other way: 1.
- The mask replaced 5 tokens, in 3 of the 127 replies. A replaced token is one the model sampled
  outside the language.
- Runaway replies: none. The longest reply is 386 tokens; the 2,048-token cap was never reached.
  (DeepSeek had eight, at the old 16,000 cap.)
- 127 prompt renders, 141 completion streams, 127 replies.
- One failure, a result on this tokenizer: mbpp_671 stopped with `no viable token among the model's
  top 36 after ...` (`engine-failure.txt`). After `ex ` on the second example line, six consecutive
  resamples each had all five likeliest tokens outside the mask, so `guided` gave up (six rounds).
  The mask at that prefix is not narrow (62,181 of 163,584 ids, main 5c44344, 2026-12-01; `set`,
  ` set`, `(` and `1` are all inside), so the model's candidates were not those. The cause is not
  diagnosed: the stream's candidates were not logged. The mask was not changed and the task was not rerun.
- The model's logprobs report bytes per token, as they did for DeepSeek.

## Free arm

128 chat calls for 50 tasks, no failures.

Files: `runs.tar.gz` (per-task records, `fireworks-free-5shot/` and `fireworks-engine-5shot/`),
`engine-summary.json`, `free-summary.json`, `ledger.jsonl` (tokens, cost and seconds per call, both
arms and the smoke run, which is the first 116 rows; no keys), `engine-failure.txt`.
