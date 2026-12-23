# 0204: A budget for each part of the yan skill

- Status: accepted (2026-12-23, under standing acceptance #2437; decisions #4149)
- Research: [What the yan skill's prose and examples buy an
  agent](https://claude.ai/artifact/GocDxrXnJoXT9yp7BL8Wsb) (#4133, 2026-12-23). Code read at main `52a8d657`.
- Rows: none yet. The row amending R289 lands with its conformance case in the lead PR that trims
  `crates/yan-cli/skill.md` (case with row, #1025): #4150.

## Summary

R289 (21.6) holds the Yan Agent primer to 500 tokens and counts the canonical example set of
`yan skill` toward it. The skill is 1,273 tokens: 635 of prose and 633 in five examples, counted with
the legacy Anthropic tokenizer the Yan Agent syntax study used. The five examples alone exceed the
budget, so R289 cannot be met together with the 5-shot prompting of 21.3. This RFC budgets the two
parts separately: the prose, which only the Yan Agent arm pays, at or under 500 tokens, and the
examples, at most five, at no more tokens than the typed-Python arm's shots. It keeps the byte bound
of decision #4135 as the way to check a budget without a tokenizer, measured per part. The prose is
rewritten to 493 tokens keeping every rule (appendix A), which is a change to the lead-owned
`conformance/cli/skill` golden.

## Evidence

- **Where the tokens go.** The system prompt is resent on every call, 2.30 to 2.38 calls per attempt
  for the Claude models of the 2026-11-14 sweep. The skill is about half of Sonnet's and Opus's input
  and output tokens per attempt, the prose about a quarter (estimate: skill counted with the legacy
  tokenizer, totals with the provider's).
- **The other arm.** The typed-Python arm gets a one-line system prompt and five shots of the same
  tasks, 673 tokens rendered (`bench/r567/run.py`, `shots/s*.py`). Yan's five shots are 633. The
  prose has no counterpart, so it is Yan's net cost in the R567 token gate.
- **More prose did not buy passes.** Primer v1 (the skill's prose, 631 tokens) against v2 (seven
  rules added for the sweep's top errors, 883), 14 models, 1,182 paired attempts: final pass 79 lost
  against 43 gained, 3.0 points worse, McNemar p = 0.001, task-bootstrap 95% CI -4.8 to -1.3. v3
  (one rule added, 694) against v1, 1,154 pairs: -1.2 (CI -2.9 to 0.4). Separate runs at
  temperature 0.3, so run noise is in both (`bench/r567/results/openrouter-followup-2026-11-14`).
- **Examples carry a new language.** 5-shot beat retrieval over the docs for Gleam and MoonBit
  (Giagnorio et al. 2026) and 21.3 rests on it; the 2026-11-03 probe went from 26/50 green at 0-shot
  to 29/50 at 5-shot (direction only). From memory, labelled in the study: demonstrations teach by
  format more than by content (Min et al., EMNLP 2022), and a grammar book's gains came from its
  example sentences, not its explanations (Aycock et al., ICLR 2025).
- **What a run can detect.** Prompt changes recover no first draft by replay; a live paired rerun at
  518 pairs detects about 4 points (first-drafts study, 2026-12-11).
- **On demand does not exist.** `yan skill` takes no flags; `yan explain CODE` (R299) is per
  diagnostic; `yan mcp` serves no `explain` tool though 21.4 lists one (#3543); `yan agent` gives the model
  no tool to fetch examples.

## Decisions

### D1: what R289's budget covers

Options:

1. **Trim the whole skill to 500 tokens.** Saves about 770 tokens a call. Five examples are 633
   tokens, so it leaves two or three examples or almost no prose: a 21.3 deviation, smaller examples
   than the Python arm's, and a cut of the part the evidence says teaches, unmeasurable below about
   4 points.
2. **One larger figure for the whole skill** (about 1,300). Fits today unedited, chosen to fit the
   result, and lets prose grow into the examples' share: the v2 case, which measured 3.0 points
   worse.
3. **A budget per part.** The prose of `yan skill`, the primer proper, at or under 500 tokens. The
   canonical example set at most five examples (21.3) and no more tokens than the typed-Python
   example set of the other arm, so the examples are neutral in the gate. Both stay in the 21.6
   token unit, as every harness prompt is. Costs a trim of about 135 prose tokens; appendix A does it
   in 493 tokens with every rule kept, by merging the two statements of the same-typed-argument rule
   and the two of the `T | None` unwrap rule, and by dropping `http.get_text`, which the toolchain
   lacks (#2222).
4. **A 500-token primer plus examples fetched on demand.** Needs a new flag or tool, a row and a
   case, and a 21.3 deviation ("not retrieved documentation"); adds a turn, which the 21.6 unit
   multiplies; and the first reply, which the examples protect, comes before the model knows it
   needs one.

Recommendation: 3.

- Decision: 3, accepted under standing acceptance #2437, 2026-12-23. The prose rewrite is a prompt
  change, so its check is pre-registered here: in the next paired R567 rerun (#3092, #3182 protocol)
  the appendix A skill is compared with the current one on the same tasks and models, and it stands
  unless the task-clustered bootstrap 95% CI of the hidden_final difference lies wholly below zero.
  If it does, the prose returns to the current wording and D1 reopens by RFC.
- Row: none yet; one row amending R289 lands in the lead PR (Spec changes).

### D2: how a budget is checked

Decision #4135 checks the whole skill against 1,580 bytes, 500 tokens at the 3.16 bytes a token of
skill.md itself. Measured bytes per token: current prose 3.36, appendix A prose 3.06, examples 2.98
(one example 2.71), Python shots rendered 3.15. At 3.16 the appendix A prose would be allowed 1,580
bytes, 516 tokens at its own ratio.

Options:

1. **Keep 1,580 bytes for the whole file.** Does not match D1, under which the whole file is over
   500 by design.
2. **Count exactly in CI with a pinned tokenizer.** #4135 rejected vendoring one; o200k cannot be
   fetched from CI; the legacy tokenizer is not one R289 names, so the count would still be a proxy.
3. **Keep the byte bound, per part, at each part's own measured ratio.** The ratio of each part is
   measured on its own text with the legacy tokenizer and recorded in the test with commit and date,
   as #4135 recorded 1,273 tokens in 4,024 bytes; the PR that edits a part re-measures it. Prose: 500
   tokens at the prose's ratio. Examples: the Python shots' rendered bytes scaled by the two measured
   ratios.

Recommendation: 3. It keeps #4135's reasons and corrects a ratio taken from another mix of text than
the one checked. For appendix A: prose bound 1,529 bytes (500 x 1,508 / 493) against 1,508; example
bound 2,119 x 2.99 / 3.15 = 2,011 bytes against 1,896.

- Decision: 3, accepted under standing acceptance #2437, 2026-12-23. Revises #4135's single 1,580-byte
  bound.
- Row: none; the counting rule is the drift test's, not spec text.

## Spec changes

21.6, the R289 line, becomes, in the lead PR, with a new row that amends R289:

> The prose of `yan skill`, the Yan Agent primer, stays at or under 500 tokens. Its canonical example
> set has at most five examples and costs no more tokens than the typed-Python example set the
> harness gives the other arm. Both count in the unit above (R289, amended by the new row).

The same PR, which is the lead's because it edits an existing conformance case:

1. `crates/yan-cli/skill.md` becomes appendix A.
2. `conformance/cli/skill/expect.stdout` becomes appendix A, and `expect.toml` cites the new row
   beside R289.
3. `spec/rows.toml` takes the new row (`tools/rows.py next 1`, numbered last), then `render` and
   `check`.
4. `crates/yan-cli/tests/skill_drift.rs`: the `top_words` KNOWN entry is removed (#4131); the budget
   test is un-ignored and split into a prose test and an example test with D2's per-part constants.

## Follow-ups

1. #4150: the lead PR that trims `skill.md` to appendix A, with the row amending R289, the
   `conformance/cli/skill` golden and the drift-test changes. It closes #4131.
2. #4151: the R567 harness takes its default primer and shots from `yan skill`.
3. #4152: the paired rerun arm with the pre-registered criterion of D1.

## Appendix A: proposed `crates/yan-cli/skill.md`

3,404 bytes and 1,133 tokens (legacy Anthropic tokenizer): prose 1,508 bytes and 493 tokens,
examples 1,896 bytes and 635 tokens. Examples 2 to 5 are unchanged; example 1 takes #4131's
`w.copy()`. The file is the text between the outer fences, ending in one newline.

`````text
You write Yan Agent, a typed Python 3.12 dialect. Differences from Python:
- No import. Qualify std names: io.print, json.parse.
- Classes hold annotated fields only. Write functions that take the record first and call them as c.f(). Build records with C(1, "a") or C(a=1, b="a").
- Sums are one line: `type Tree = Leaf(value: int) | Node(left: Tree, right: Tree)`. Match with `case Leaf():` or `case Node(left=l, right=r):`.
- No try, except, raise or async. A fallible function is `-> T fail E` (`-> fail E` if it returns nothing): `return v` succeeds, `fail e` fails, `x?` propagates.
- `xs.get(i)`, `d.get(k)`, `s.parse_int()` and `s.parse_float()` return `T | None`. Unwrap before use: `x else y` (also on failure), `x else return`, `x else fail E(...)` or `x?`. `xs[i]` is bounds-checked.
- Locals are plain `x = e`. A parameter you mutate is `var p: T`, passed as `&x`; `take p: T` consumes it. Store a borrowed str or list as `x.copy()`.
- Annotate every parameter and the return, then capabilities: `-> T uses net, io`.
- Strings have no len(s) or s[i]: use s.char_count(), s.byte_len(), s.chars().
- int is 64-bit and overflow panics; bigint is unbounded. `/` on ints gives float.
- `par [f(x)? for x in xs]` runs the calls in parallel.
- Pass same-typed parameters by keyword, `f(a=x, b=y)`, unless the argument is a literal or a name equal to the parameter (E210).
- `pre`, `post` and `ex` lines open the body, after the docstring: `ex f(1) == 2`. In `post`, `out` is the result.

Examples:

```yag
def top_words(text: str, k: int) -> list[tuple[str, int]]:
    pre k >= 0
    ex top_words("b a b", 1) == [("b", 2)]
    counts: dict[str, int] = {}
    for w in text.lower().split():
        counts[w] = (counts.get(w) else 0) + 1
    pairs = [(w.copy(), n) for w, n in counts.items()]
    pairs.sort(key=lambda p: (-p[1], p[0]))
    return pairs[:k]
```

```yag
type ConfigErr = BadLine(line: int, msg: str) | DupKey(key: str)

def parse_config(src: str) -> dict[str, int] fail ConfigErr:
    ex parse_config("a = 1\n# c\nb=2") == Ok({"a": 1, "b": 2})
    ex parse_config("a=1\na=2") == Err(DupKey(key="a"))
    out: dict[str, int] = {}
    n = 0
    for raw in src.splitlines():
        n += 1
        line = raw.strip()
        if line == "" or line.startswith("#"):
            continue
        key, sep, val = line.partition("=")
        if sep == "":
            fail BadLine(n, "missing =")
        key = key.strip()
        if key in out:
            fail DupKey(key.copy())
        out[key] = val.strip().parse_int() else fail BadLine(n, "bad int")
    return out
```

```yag
def second_largest(xs: list[int]) -> int | None:
    """Second largest distinct value of xs, or None."""
    ex second_largest([3, 1, 3, 2]) == 2
    ex second_largest([5, 5]) is None
    vals = sorted({x for x in xs})
    if vals.len() < 2:
        return None
    return vals[vals.len() - 2]
```

```yag
def diffs(xs: list[int]) -> list[int]:
    """Differences between consecutive elements."""
    ex diffs([1, 4, 9]) == [3, 5]
    out: list[int] = []
    for i in range(1, xs.len()):
        out.append(xs[i] - xs[i - 1])
    return out
```

```yag
def is_sorted(xs: list[int]) -> bool:
    """True when xs is in non-decreasing order."""
    ex is_sorted([1, 2, 2]) == True
    ex is_sorted([2, 1]) == False
    for a, b in zip(xs, xs[1:]):
        if a > b:
            return False
    return True
```
`````
