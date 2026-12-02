# Property tests of the standard library

A package of property tests (R301) for `yan test --fuzz` (R303), part of #2460. Each test checks
runtime code against an independent oracle: a round trip, a plain-list model, or a second way of
computing the same value. Plain `yan test` runs each with 100 cases and stays fast and
deterministic; the fuzz loop runs `yan test --fuzz all` here.

```sh
cd examples/props-std
yan test                                   # every property, 100 cases each
yan test --fuzz all --for 5m               # coverage-guided, round-robin
yan test --fuzz strings.test_slice_model --for 30s
```

| Module | What it checks |
|---|---|
| `strings.yag` | `split`/`join`, `replace` against `split`/`join`, `partition`, `find`/`rfind`, slices with steps against a written-out Python slice, padding, case and strip idempotence, `int` text round trip, `ord`/`chr`, code point order, char classes, `str` dict keys |
| `collections.yag` | `sort` and stable `sort(key=)` against insertion sort, `bisect`/`insort` against a scan, slices against the Python slice model, `insert` clamping, `remove_at`, `remove`, `index`/`count`, `map`/`filter`/`fold`, `dict` against a list of pairs, `setdefault`, `set` against lists |
| `containers.yag` | `deque` (rotate, both ends, `maxlen`), `heap` (`pop` order, `pushpop`, `into_sorted`), `sorted_set` and `sorted_dict` (`floor`, `ceiling`, `range`, pops) against lists |
| `encoding.yag` | hex and base64 round trips and lengths, the other base64 alphabet, UTF-8 strict and lossy decoding of any bytes, `bytes` slicing, `find` and order |
| `numbers.yag` | floor `//` and `%`, `/` rounding, bit and shift identities, `int`/`float` conversion, `round` half to even, `floor`/`ceil`, `gcd`/`lcm`, `:x`/`:o`/`:b` output read back, alignment specs, `.Nf` closeness |

Skipped tests are renamed `skip_test_...` (std.test has no skip marker) and name their issue:
`numbers.skip_test_isqrt` (#2469), `numbers.skip_test_float_repr_round_trip` and
`strings.skip_test_float_text_round_trip` (#2468). Rename them back in the fix.

`std.json` values and the typed codec are not testable yet (`json.Value` and `json.parse` are E017),
so only `json.parse_float` is covered.
