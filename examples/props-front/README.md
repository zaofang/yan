# Property tests of the self-hosted Yan Core reader

A package of property tests (R301) for `yan test --fuzz` (R303), part of #2460.

The Rust parser and checker cannot be reached from Yan code: std has no function that parses or
checks Yan, and a test module cannot name another module's items. The nearest front end that Yan
code can run is the self-hosted Yan Core reader in `selfhost/s0` (#1505): its lexer, its parser
with error recovery and its canonical printer. `reader.yn` holds the tests, then a copy of
`core_lex.yn`, `core_parse.yn` and `core_print.yn`. Regenerate the copy with
`uv run python -m tools.props_front`; `tools/selftest/test_props_front.py` fails when it is stale.

| Test | Property |
|---|---|
| `test_any_text_reprints_to_a_fixed_point` | for any text, whatever module the reader recovers prints to text that parses with no diagnostics and prints back to itself |
| `test_fragments_reprint_to_a_fixed_point` | the same, for text built from Yan Core keywords, punctuation and literals, so inputs reach item and expression parsing |

```sh
cd examples/props-front
yan test                          # each property with 100 cases; most of the time is checking the module
yan test --fuzz all --for 5m
```
