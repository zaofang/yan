# Should Yan Agent's Python floor move from 3.12 to 3.14 or 3.15? (S4)

Study S4, 2026-12-01. yan at main 7a5ed0fe. Harness `bench/s4`
(tasks, runner, feature detector, analysis); raw results
`bench/s4/results-claude.jsonl`.

## Question

Yan Agent is "shaped like typed Python 3.12" (13, law 10: with types, contracts and section 14
constructs removed, a program SHOULD be valid Python 3.12). `yan export --python` targets CPython 3.12
and the Python bridge check runs exported programs under it (23, 24). Should that floor move to 3.14
or 3.15?

## What each floor would bring

Releases (python.org, 2026-12-01): 3.12 security-only, end of life 2028-10; 3.13 to 2029-10; 3.14
to 2030-10; 3.15.0 released 2026-10-09 (3.15.2 on 2026-10-25), to 2031-10.

| feature | version | in Yan Agent today | if the floor moved |
|---|---|---|---|
| template strings (PEP 750) | 3.14 | yes (R452), but export refuses them ("template string") | law 10 would stop contradicting R452; export could keep them |
| deferred annotations (PEP 649/749) | 3.14 | forward references already allowed | export could drop `from __future__ import annotations`; no surface change |
| type parameter defaults (PEP 696) | 3.13 | no (`tparam` has no default) | only by RFC with evidence of benefit (law 11); none found |
| `except A, B:` without parentheses (PEP 758) | 3.14 | no `try` in Yan Agent (E120) | nothing |
| explicit lazy imports (PEP 810) | 3.15 | imports are resolved at compile time | nothing for the surface to control |
| unpacking in comprehensions (PEP 798) | 3.15 | no | a flatten spelling; low demand (below) |
| `frozendict` (PEP 814) | 3.15 | no | a possible export target for immutable maps |
| fractional-part grouping in format specs | 3.14 | E017 (17.3 follows 3.12) | would extend R1299 |

The only 3.13+ construct yan already has is the t-string, and it is the reason law 10 is already false
for some programs today.

## Do models write the newer shape as well as the 3.12 shape?

Method: 36 small tasks in nine groups, one group per feature: three 3.12 controls (PEP 695 generics,
the `type` statement, PEP 701 f-strings), PEP 696 defaults (3.13), t-strings and deferred annotations
(3.14), lazy imports, comprehension unpacking and `frozendict` (3.15). Each task runs in two
conditions: `plain` (target version only; the model chooses its idiom) and `named` (the feature named,
no syntax shown). Hidden tests run under the group's CPython (3.12.3, 3.13.18, 3.14.6, and 3.15.0b4,
the newest uv build here, feature-frozen since beta 1). An AST check records whether the first draft
used the feature. Claude Haiku 5.5, Sonnet 5.5, Opus 5.5 and Fable 5.2, two repeats: 576 runs, one
repair round.

| era | condition | runs | pass@1 | after repair | first draft uses the feature |
|---|---|---:|---:|---:|---:|
| 3.12 controls | plain | 96 | 100% | 100% | 86% |
| 3.12 controls | named | 96 | 100% | 100% | 100% |
| 3.13 | plain | 32 | 100% | 100% | 97% |
| 3.13 | named | 32 | 100% | 100% | 100% |
| 3.14 | plain | 64 | 98% | 100% | 92% |
| 3.14 | named | 64 | 95% | 100% | 100% |
| 3.15 | plain | 96 | 100% | 100% | 46% |
| 3.15 | named | 96 | 100% | 100% | 100% |

- Accuracy does not separate the eras. The five first-draft failures are all one task (`mutual`), where
  the test built `Author()` without the name the models required: a task wording issue, not syntax.
- Every 3.14 feature is used unprompted as often as the 3.12 controls (t-strings 100%, deferred
  annotations 84%, PEP 695 generics 84%, f-string quote reuse 75%).
- 3.15 idioms are not yet the default: lazy imports 34% and comprehension unpacking 28% unprompted;
  `frozendict` 75%.
- Limits: Claude models only (this session has no other vendors' keys; the follow-up below runs them),
  small tasks at ceiling. The result says these models know the syntax, not that a larger yan surface
  is free.

## Export compatibility

- Python 3.12 is still the system Python of Ubuntu 24.04 LTS. Ubuntu 26.04 LTS ships 3.14 (linuxize;
  one pre-release guide said 3.13). SPEC 0, which the scientific Python stack follows, stopped
  supporting 3.12 in Q4 2026.
- uv and pyenv install any version in seconds, so a 3.14-only export would cost users little, but it
  would make exported code fail on the default interpreter of the most widespread LTS until 2028.
- Keeping export at 3.12 needs one thing: t-strings. A small shim (`Template`, `Interpolation` with
  the `string.templatelib` API, used only when that module is missing) lowers them exactly.

## Recommendation

1. **Surface floor: Python 3.14.** Law 10 becomes "SHOULD be valid Python 3.14"; 13 says "shaped like
   typed Python 3.14"; the 26 decision log row follows. This makes the spec agree with R452, and the
   data shows models write 3.14 code as well and as readily as 3.12 code. No 3.13 to 3.14 construct is
   added to the surface by this change.
2. **Not 3.15.** Its syntax adds nothing yan needs (lazy imports have nothing to control; comprehension
   unpacking and `frozendict` are conveniences models do not reach for yet). Revisit at the next edition.
3. **Export floor stays CPython 3.12** until 3.12's end of life (2028-10): `yan export --python` lowers
   t-strings through the shim on 3.12 and 3.13 and uses `string.templatelib` on 3.14+. The Python bridge
   check (23, 24) runs under 3.12 and 3.14. Raising the export floor to 3.14 is dated for 2028-10.
4. **Import** (17.8, R931) reads typed Python 3.12 and later, which the Ruff parser already does
   (#2419); t-strings import as Yan Agent t-strings.
5. **Format specs** (17.3) stay at CPython 3.12's set, which 3.14 prints identically; 3.14's fractional
   grouping stays E017 while export targets 3.12.

Changes: RFC and spec rows (02 law 10, 13 intro, 17.8 import and export, 23 golden programs, 24 Python
bridge row, 26 decision log); `export.rs` t-string lowering with a conformance case run under both
interpreters; CI's bridge job gains a 3.14 leg (`ci.yml` pins `python-version: "3.12"` at lines 210
and 300).

## Issues filed

#2429 (RFC and spec rows), #2430 (export t-string lowering, bridge check on 3.12 and 3.14).

## Cost

576 runs through `claude -p`, billed to the session's Claude credits; no third-party spend.
