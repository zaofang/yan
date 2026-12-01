## Pass rates

| suite | model | arm | tasks | pass@1 | after repair | first draft compiles |
|---|---|---|---:|---:|---:|---:|
| gen | accounts/fireworks/models/deepseek-v4p1-flash-1017 | py | 60 | 73% | 72% | 98% |
| gen | accounts/fireworks/models/deepseek-v4p1-flash-1017 | yag | 60 | 48% | 68% | 97% |
| gen | accounts/fireworks/models/glm-5p3 | py | 60 | 82% | 83% | 100% |
| gen | accounts/fireworks/models/glm-5p3 | yag | 60 | 72% | 88% | 98% |
| gen | accounts/fireworks/models/kimi-k3p1-pro | py | 60 | 80% | 80% | 97% |
| gen | accounts/fireworks/models/kimi-k3p1-pro | yag | 60 | 68% | 77% | 97% |
| gen | accounts/fireworks/models/qwen4-max | py | 60 | 72% | 72% | 93% |
| gen | accounts/fireworks/models/qwen4-max | yag | 60 | 60% | 77% | 93% |
| gen | google/gemini-4-carbon | py | 60 | 97% | 97% | 100% |
| gen | google/gemini-4-carbon | yag | 60 | 92% | 93% | 100% |
| gen | openai/gpt-6.2-astra | py | 60 | 88% | 88% | 60% |
| gen | openai/gpt-6.2-astra | yag | 60 | 67% | 83% | 88% |
| gen | x-ai/grok-4.7 | py | 60 | 87% | 87% | 98% |
| gen | x-ai/grok-4.7 | yag | 60 | 77% | 77% | 97% |
| hard | accounts/fireworks/models/deepseek-v4p1-flash-1017 | py | 36 | 100% | 100% | 89% |
| hard | accounts/fireworks/models/deepseek-v4p1-flash-1017 | yag | 36 | 78% | 92% | 72% |
| hard | accounts/fireworks/models/deepseek-v4p1-flash-1017 | yn | 36 | 61% | 78% | 92% |
| hard | accounts/fireworks/models/glm-5p3 | py | 36 | 86% | 97% | 94% |
| hard | accounts/fireworks/models/glm-5p3 | yag | 36 | 81% | 97% | 97% |
| hard | accounts/fireworks/models/glm-5p3 | yn | 36 | 92% | 92% | 86% |
| hard | accounts/fireworks/models/kimi-k3p1-pro | py | 36 | 83% | 86% | 56% |
| hard | accounts/fireworks/models/kimi-k3p1-pro | yag | 36 | 75% | 83% | 72% |
| hard | accounts/fireworks/models/kimi-k3p1-pro | yn | 36 | 92% | 92% | 72% |
| hard | accounts/fireworks/models/qwen4-max | py | 36 | 92% | 100% | 78% |
| hard | accounts/fireworks/models/qwen4-max | yag | 36 | 72% | 89% | 86% |
| hard | accounts/fireworks/models/qwen4-max | yn | 36 | 72% | 92% | 81% |
| hard | google/gemini-4-carbon | py | 36 | 89% | 97% | 100% |
| hard | google/gemini-4-carbon | yag | 36 | 100% | 100% | 100% |
| hard | google/gemini-4-carbon | yn | 36 | 97% | 100% | 100% |
| hard | openai/gpt-6.2-astra | py | 36 | 97% | 97% | 58% |
| hard | openai/gpt-6.2-astra | yag | 36 | 94% | 97% | 100% |
| hard | openai/gpt-6.2-astra | yn | 36 | 92% | 100% | 97% |
| hard | x-ai/grok-4.7 | py | 36 | 94% | 97% | 92% |
| hard | x-ai/grok-4.7 | yag | 36 | 86% | 94% | 100% |
| hard | x-ai/grok-4.7 | yn | 36 | 83% | 94% | 97% |

## Diagnostics in failed rounds, yan arms, by construct

| construct | diagnostics | share | first-round | task runs hit |
|---|---:|---:|---:|---:|
| types | 98 | 30% | 23 | 60 |
| syntax | 55 | 17% | 38 | 51 |
| agent rules | 51 | 16% | 2 | 35 |
| names and std API | 45 | 14% | 6 | 32 |
| ownership | 32 | 10% | 1 | 29 |
| unknown | 16 | 5% | 15 | 16 |
| failure handling | 13 | 4% | 2 | 9 |
| contracts | 11 | 3% | 0 | 10 |
| effects | 8 | 2% | 6 | 8 |

## Top codes

| code | construct | count | meaning |
|---|---|---:|---|
| E201 | types | 90 | type mismatch, with the differing parts of the two types marked |
| E100 | syntax | 39 | unexpected token; the expected set is listed |
| E200 | names and std API | 33 | unresolved name, including std items newer than the package's yan version |
| W806 | agent rules | 18 | code special-cases literal ex inputs |
| E017 | agent rules | 16 | construct this toolchain does not support yet, reported at the construct; checking continues (R649) |
| P006 | agent rules | 16 | patch touches a protected target without a human confirmation token |
| E403 | ownership | 14 | assignment to an immutable binding |
| E413 | ownership | 13 | implicit copy of a heap-backed value (fix inserts copy or share) |
| E315 | failure handling | 13 | fallible call without ? or else where no Result is expected; fix inserts ? (R424) |
| E203 | names and std API | 12 | no such field or method; nearest names suggested |
| N18 | unknown | 8 |  |
| E301 | effects | 8 | missing capability (fix inserts uses) |
| E602 | contracts | 8 | recursion without decreases |
| E202 | syntax | 7 | wrong number of arguments, or unknown keyword or label argument |
| E221 | types | 5 | type does not implement a required trait; the trait's @diagnostic hint is shown when present |
| E401 | ownership | 5 | use after move |
| N10 | unknown | 5 |  |
| E241 | types | 3 | annotation needed: inference would need search |
| N53 | unknown | 3 |  |
| E312 | contracts | 2 | non-unit result discarded |
| E404 | syntax | 2 | missing & on an inout argument |
| E210 | syntax | 2 | keyword or label arguments required (parameters share a type) |
| E310 | contracts | 1 | missing From conversion |
| E102 | syntax | 1 | unclosed bracket, string or block |
| W111 | syntax | 1 | value name longer than 32 characters |

## Compiled but wrong at first draft (hidden tests), by task category

- yag : 129
- yag safety: 21
- yn safety: 20
- yag ownership: 10
- yn ownership: 5
- yn failure: 4
- yn determinism: 3
- yag determinism: 3
- yn numbers: 2
- yn concurrency: 2
- yag numbers: 2
- yn sums: 1
- yag bits: 1
- yag concurrency: 1
- yag contracts: 1
- yn contracts: 1
