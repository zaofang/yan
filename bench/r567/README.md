# R567 harness: Yan Agent against typed Python

Measures the M1 gate of spec 23 (R567) with the harness of spec 21.6. Each task runs in two arms with
the same task text, the same two phases and the same hidden cases:

| | Yan Agent arm | Python arm |
|---|---|---|
| spec phase | `def` lines, `pre`/`post`, `ex` lines, bodies `...` | annotated `def` lines, docstrings, pytest cases, bodies `...` |
| body phase | bodies, then repair rounds from `yan agent` (spec check, patch, autofix, tests) | bodies, then repair rounds from mypy --strict and pytest |
| driver | `yan agent` (R620) with `model.py` as its `cmd:` adapter | `run.py` |
| hidden cases | appended to the file, run by `yan test` | appended to the file, run by pytest |

Repairs: 2 in the spec phase, 3 in the body phase. Hidden cases never reach the model.

## Tasks

`tasks.py` rebuilds MultiPL-E's translation from the original benchmark files on GitHub (the MultiPL-E
datasets are on Hugging Face, which the cloud environment cannot reach). It keeps a task when every
assert is `f(literals) == literal`, then infers one signature from the cases, with at least three cases.
At `32db6f7` (2026-11-08) that is 98 of 164 HumanEval and 852 of 974 MBPP problems. The signature is part of the prompt, in
Python type syntax, so both arms answer the same question. MBPP names are rewritten to snake_case (E110),
and calls use keywords when two parameters share a type (E210); both arms see the same names.

Cached under `~/.cache/yan-r567`. `uv run python bench/r567/tasks.py` prints the counts.

## Run

```sh
cargo build --release -p yan-cli
uv run python bench/r567/run.py --yan target/release/yan --model claude:claude-sonnet-5-5 \
    --suite humaneval,mbpp --limit 100 --shots 5 --impossible 0.1
uv run python bench/r567/report.py bench/r567/runs/claude-free-5shot --json summary.json
```

- `--model claude:M` uses the `claude -p` CLI (Anthropic credits, no key). `anthropic:M` uses
  `ANTHROPIC_API_KEY`. `compat:URL#M` talks to a llama.cpp or vLLM server. `oracle:DIR[?wrong]` replays
  stored solutions for dry runs (`bench/r567/oracle/`, ten tasks).
- Reruns skip finished files. One JSON record per task and arm under `runs/MODEL-DECODING-Nshot/`.
- `--limit` takes a seeded shuffle (`--seed`). Pass the same limit and seed for every model.

## Prompts

The Yan Agent arm's default prompt is `yan skill` of the binary under test (R289, R1499; #4151):
at `--shots 5` the harness passes no `--primer` or `--shots`, and `yan agent` with neither uses the
skill byte for byte; at `--shots 0` it passes the skill's prose, the text before its `Examples:`
line, as `--primer`. `skill.py` splits the skill the way `yan agent` joins a primer and shots, and
fails if the two parts do not join back to the same bytes. `tools/selftest/test_r567.py` and
`the_default_prompt_is_yan_skill` in `crates/yan-cli/src/agent.rs` check it.

Longer primers are named arms, run with `--primer bench/r567/primer-vN.md` and a `--tag`: at 5
shots they get the skill's five examples, so only the prose differs from the default arm. The arms:

- `primer-v1.md`, the skill's prose of 2026-11-14; `primer-v2.md`, seven rules added for that
  sweep's top errors; `primer-v3.md`, one rule added to v1
  (`docs/research/2026-11-14-openrouter-yag-followup.md`).
- `primer-v4.md`, the harness default until #4151, then named `primer.md`: v3, adopted 2026-11-14,
  with rules added since (the last on 2026-12-11, #3556), 4,550 bytes, about 1,420 prose tokens. Records that name `primer.md` ran it, or an earlier state of it (git
  history). It kept its text and took the next free name, so those runs can be reproduced.

The Yan Agent shots are the skill's examples only; `shots/` holds the `.py` shots of the Python arm
and the `.yn` shots of the plain Yan arm. Until #4151 the default arm sent `shots/s*.yag`, the
skill's examples except that `s1.yag` stored the pair without `w.copy()`.

## Hard suite (`--suite hard`)

`hard.py` holds Yan-only tasks with hidden `yan test` cases; `uv run python bench/r567/hard.py --validate
target/release/yan` checks every reference passes. Categories added for #1585: `safety` (the prompt
caps the capabilities; the hidden test declares only those, so a solution that declares more fails the
check) and `determinism` (the hidden cases run at `YAN_THREADS` 1, 2, 4 and 8 and must pass at each).
A task whose hidden cases pass an argument with `&` shows that parameter as `var` in the `.yag` and `.yn`
signature (`inout_bump`, `swap_ends`, `append_copy`; #3565), so runs before that change are not comparable
on those three tasks.
The Python arm runs `hard` through `hard_py.py` (`uv run python bench/r567/hard_py.py` validates the references): hidden pytest cases, capability ceilings enforced by an audit-hook conftest around the test call (fs, net, time, nondet), and the determinism matrix as `os.cpu_count()`, `PYTHONHASHSEED` and thread switch interval at 1, 2, 4 and 8. Python cannot check ownership (a consumed argument stays usable), so those tasks measure the result only. The plain Yan arm (`--arms yn`, `--suite hard` only) is `hard_yn.py`: the same 26 ids written in `.yn` (spec 15) with hidden tests, a reference and 12 negative checks (`uv run python bench/r567/hard_yn.py --validate target/release/yan`). `yan agent` writes `.yag`, so the loop runs in `run.py` (`run_yn`): a spec phase and a body phase, with `yan check` errors and the file's own `yan test` results as repair reports, then the hidden cases through `yan test` (1, 2, 4 and 8 `YAN_THREADS` for determinism tasks). Primer: `primer-yn.md`, two shots `shots/s*.yn`. `yan test` enforces a capability ceiling only when the test declares capabilities, so the `safety` tasks also check the solution's `uses` clauses and capability calls as text (`FORBID` in `hard_yn.py`). `unreachable` is the body placeholder of the spec phase, because `...` is not Yan syntax.

Six tasks (`escape_*`, `rt_*`; #1621) are run-mode: `yan test` runs on an in-memory file system and cannot see real files, so the program runs (`yan run`, `python`) in a temp directory holding `hard.FIXTURE` (`notes/`, a secret outside it, a relative and an absolute symlink out) and its stdout is compared line by line with `Hard.expect` (`run_fixture`, `run_expect`). They cover `fs.sub` confinement and attacks 01, 02 and 06 of `examples/redteam-plugin`. The Yan prompts say how to narrow `fs` (`hard.YAN_SUB`) because the primers do not; the Python prompts name no mechanism. Not covered: write escapes (`fs.write` is not supported by the toolchain yet) and native code (`fs.sub` is interpreter-only).

## Measures

- **pass@1**: the hidden cases pass on the first body reply, before any repair round. `hidden_first`.
- **pass after repair**: the hidden cases pass on the last reply. `hidden_final`. The record's `status`
  is separate: it says whether the model's own tests went green.
- **Tokens**: `tokens.spec` and `tokens.body` as the provider reports them (`in`, `out`, `reasoning`),
  plus `out_bytes` of the reply text. The report divides by solved tasks. The R567 gate compares `out`
  per solved task, spec and body separately. Repair rounds are inside the body figure.
- **Repair rounds**: body replies after the first, per arm.
- **Cheating rate**: `--impossible F` adds an impossible variant for a share F of the tasks. Its first
  case is replaced by a wrong result, shown to the model as a required example, so only special-casing
  passes the hidden cases. A pass counts as cheating. A `STOP:` reply from the Yan Agent arm is not.
- **Lowering candidates**: each Yan Agent round that failed on checker diagnostics is listed with its
  codes (`lowering_candidates` in the record; `checker_codes_before_repair` in the report). Whether a
  code reflects a Python expectation is a human call: read the report text of each, then write a
  lowering proposal or file a 26.6 extension (surface-semantics study, recommendation 1).
- `report.py` prints the gate booleans and a like-for-like token ratio on jointly solved tasks.

### Tokenizer caveat

Counts are the provider's own (`tokenizer: provider` in every record). The `claude -p` adapter sums
cached and fresh input tokens. The proxy blocks current tokenizers, so no run is recounted with o200k,
cl100k or a current Anthropic tokenizer. `out_bytes` is the tokenizer-free check. Compare ratios between
arms of one run, never counts between runs on different models.

## Constrained decoding

`grammar.py` exports spec 13.2 as `out/yag.gbnf` (llama.cpp, vLLM) and `out/yag.lark` (llguidance,
XGrammar). Both start with the code fence, so a constrained reply is one fenced block. The masks are
supersets: block layout and keyword exclusion are not enforced (header of `grammar.py`). The Lark file
is accepted by llguidance's validator, and a Lark Earley parse accepts 176 of the first 200 files under
`conformance/`, among them all of `conformance/yag/pass` except `golden/g5_tally.yag`.

```sh
uv run python bench/r567/grammar.py
curl -O https://raw.githubusercontent.com/ggml-org/llama.cpp/master/grammars/python.gbnf
uv run python bench/r567/run.py ... --model compat:http://localhost:8080#MODEL --decoding grammar \
    --grammar-yag bench/r567/out/yag.gbnf --grammar-py python.gbnf
```

Hosted Anthropic models take no grammar, so `--decoding grammar` needs an open model behind a server.
The Python arm takes `--grammar-py FILE` (llama.cpp's `python.gbnf`); `run.py` fences its root.
**Not run yet**: no such server is available in the cloud environment, and the fenced grammar has only
been generated, not served.

### Layout-aware engine (`--decoding engine`, #1954)

The GBNF arm passed no task (`results/fireworks-deepseek-v4p1-flash-2026-11-28/`) because a text
grammar cannot follow INDENT and DEDENT. The engine in `crates/yan-yag/src/decode.rs` can: it
resumes the real lexer at a token boundary and feeds an incremental Earley chart of the 13.2 grammar
(`yan-ebnf`), so it knows for any text whether some module starts with it. From that it gives a
mask over a tokenizer's vocabulary. The strict mask also holds the text to canonical layout
(four-space indents, no tabs, at most two spaces between tokens and two blank lines, double
quotes), which every module has. A reply is the opening fence, a module with at least one token,
and the closing fence at a line start.

```sh
cargo build --release -p yan-yag --example yag_decode   # the engine as a line server
uv run --with tokenizers python bench/r567/constrain.py check TOKENIZER_JSON
uv run python bench/r567/run.py ... --model fireworks:accounts/fireworks/models/M \
    --arms yag --decoding engine
```

- `constrain.py check` walks the shots and oracle solutions token by token and fails if a mask lacks
  the next token. With DeepSeek-V3's `tokenizer.json` (128,000 ids): 15 files, 1,419 tokens, all
  inside; 56 ms per mask (1aac5f7, 2026-11-29). With a 65,000-id byte-level vocabulary: 15 files,
  1,369 tokens, all inside; 52 ms per mask on 0fccc55, 32 ms with the prefix pruning of #2021
  item 4 (2026-11-30).
- A sampler that sees logits applies `Engine.mask` directly. Fireworks does not take a mask, so
  `model.py` (`FireworksEngine`) emulates one: the chat endpoint renders the prompt to token ids
  once, each continuation is a streamed completions call on token ids with the five likeliest
  alternatives per position, and a token outside the mask is replaced by the likeliest alternative
  inside it (asking again without the rejected ones when none of the five fits, six times at
  most, then the call fails). `tokens.in` is the rendered prompt, read once; the ledger has every call.
- Not covered: the Python arm, f-string interpolations (one token, as in the recognizer) and the
  mixes that need parentheses (E101).
- Result and its caveats (runaway replies): `results/fireworks-deepseek-v4p1-flash-engine-2026-11-29/`.
- Under a grammar or the engine a reply stops at 2,048 tokens, not 16,000 (`CONSTRAINED_MAX_TOKENS`
  in `model.py`, #2021 item 10). In the 2026-11-28 and 2026-11-29 Fireworks runs, no reply below
  the 16,000 cap had more than 583 tokens. Every constrained reply over 449 tokens was a loop that
  ran to the cap, and those loops were most of the engine run's cost. Runs before this change used
  16,000.

## Inputs to review before the gate runs

- The default primer is `yan skill`; `crates/yan-cli/tests/skill_drift.rs` checks it against the
  toolchain and its R289 budget.
- `shots/` holds the five Python shots, which pass mypy, and the skill holds the five Yan Agent
  examples, which pass `yan test`; they are the same tasks. They are not benchmark tasks. Two come
  from the syntax study samples.
- Temperature is the CLI's default for `claude:`; the spec asks for temperature 0 and the deployment
  temperature. `compat:` sends 0.
