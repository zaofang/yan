# Differential programs

Programs `tools.difftest` runs on every backend beside the conformance run cases, the bench
programs and the examples, comparing each backend's stdout, exit status and diagnostics with the
interpreter's (DL5). Each one exercises a construct no conformance case prints a result of yet,
so a divergence there would pass the differential run unseen.

An agent that fixes an interpreter/native divergence adds a program here in the same PR, and
files the reproducing conformance case for the lead (DL4, practice 2): the case pins the
interpreter's output to the spec, the program here keeps every backend agreeing with it.

| Program | What it compares | Issue |
|---|---|---|
| `derived_ord.yag` | `@derive(Ord)` on records, sums and newtypes: `<`, `<=`, `>`, `>=`, a bound `T: Ord`, tuples and lists of them, `sorted`, `sorted_set`, `heap`, `sorted_dict` | #2868 |
| `f32_binary32.yag` | `float32` as binary32: a literal rounded once from its decimal value, `+`, `-`, `*` rounded once, `sum` in binary32, `==`/`<`, `min`, `max`, `sorted`, `total_cmp`, overflow to `inf`, subnormals, and printing as the shortest binary32 digits; native refuses `f32` (E017) | #2892 |
| `float_keys.yag` | the containers that take float keys (`sorted_dict`, `sorted_set`: NaN keys found and counted once, -0.0 and 0.0 one key), floats as `dict` values; a float `dict` key or `set` element is E221 | #2892 |
| `float_order.yag` | the order `Ord` gives floats (7.7): `<`, `<=`, `>`, `>=` on a bare float and in a generic body, NaN and signed zeros, a derived `Ord` with a float field, tuples, lists, `sorted`, `min`, `max`, `sorted_set`, `heap`; `==` IEEE | #2876 |
| `nullary_compare.yag` | comparisons of two bare nullary variants; `min` and `max` of two values of any `Ord` type and over an iterator with a non-`int` key | #2875, #2880 |
