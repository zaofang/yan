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

## Diagnostics in failed rounds, yan arms, by construct

| construct | diagnostics | share | first-round | task runs hit |
|---|---:|---:|---:|---:|
| types | 76 | 30% | 13 | 43 |
| syntax | 47 | 18% | 35 | 43 |
| agent rules | 36 | 14% | 2 | 27 |
| names and std API | 35 | 14% | 6 | 23 |
| ownership | 26 | 10% | 1 | 23 |
| unknown | 11 | 4% | 10 | 11 |
| contracts | 9 | 4% | 0 | 8 |
| failure handling | 9 | 4% | 2 | 6 |
| effects | 8 | 3% | 6 | 8 |

## Top codes

| code | construct | count | meaning |
|---|---|---:|---|
| E201 | types | 72 | type mismatch, with the differing parts of the two types marked |
| E100 | syntax | 35 | unexpected token; the expected set is listed |
| E200 | names and std API | 24 | unresolved name, including std items newer than the package's yan version |
| W806 | agent rules | 15 | code special-cases literal ex inputs |
| E017 | agent rules | 14 | construct this toolchain does not support yet, reported at the construct; checking continues (R649) |
| E403 | ownership | 14 | assignment to an immutable binding |
| E203 | names and std API | 11 | no such field or method; nearest names suggested |
| E413 | ownership | 9 | implicit copy of a heap-backed value (fix inserts copy or share) |
| E315 | failure handling | 9 | fallible call without ? or else where no Result is expected; fix inserts ? (R424) |
| E301 | effects | 8 | missing capability (fix inserts uses) |
| E602 | contracts | 6 | recursion without decreases |
| P006 | agent rules | 6 | patch touches a protected target without a human confirmation token |
| N10 | unknown | 5 |  |
| E202 | syntax | 5 | wrong number of arguments, or unknown keyword or label argument |
| N18 | unknown | 3 |  |
| E401 | ownership | 3 | use after move |
| N53 | unknown | 3 |  |
| E221 | types | 2 | type does not implement a required trait; the trait's @diagnostic hint is shown when present |
| E241 | types | 2 | annotation needed: inference would need search |
| E312 | contracts | 2 | non-unit result discarded |
| E404 | syntax | 2 | missing & on an inout argument |
| E210 | syntax | 2 | keyword or label arguments required (parameters share a type) |
| E310 | contracts | 1 | missing From conversion |
| E102 | syntax | 1 | unclosed bracket, string or block |
| E504 | syntax | 1 | integer indexing or len on str |

## Compiled but wrong at first draft (hidden tests), by task category

- yag : 90
- yag safety: 19
- yn safety: 15
- yag ownership: 8
- yn ownership: 4
- yn failure: 3
- yn determinism: 2
- yag numbers: 2
- yn numbers: 1
- yn sums: 1
- yn concurrency: 1
- yag bits: 1
- yag determinism: 1
- yag contracts: 1
- yn contracts: 1
