# 0163: Example verdicts in the doc index and the agent view

- Status: accepted
- Research: this RFC (prior art below); measurements on `examples/tally/package` and the two new
  conformance cases at the commit of this RFC's PR, 2026-12-02; #2370 item 5
- Rows: R1333, R1334

## Summary

`yan doc` marks each `ex` line and doc fence of the HTML site as checked or not, from the verdicts
`yan test` left in the verdict cache (R314, R315; #2331, PRs #2352, #2369, #2401). The two machine
outputs do not: the JSON doc index (`yan doc --json`, versioned and frozen per edition, R312, 20.2)
and the agent view (`yan doc --agent`, `llms.txt`). An agent reading either cannot tell an example
that passed from one that failed or was never run, so it copies a broken example as readily as a
working one. This RFC adds, as an additive and versioned change, a per-module `examples` map from
test id to verdict in doc index schema 5, and marks in the agent view the `ex` lines that did not
pass. Nothing runs: both read the verdict cache as the site does.

## Prior art

- **rustdoc JSON** (`--output-format json`, `rustdoc-json-types`) carries a single integer
  `format_version` at the root, bumped on every change to the format, and readers are expected to
  check it. Items live in `index`, a map keyed by item id, which other parts of the document refer
  to. It carries no test results: `cargo test --doc` reports doctest outcomes separately, by a test
  name made of file, item path and line.
- **Go.** `go doc` shows examples without results. `go test -json` (`test2json`) reports each test,
  examples included (`ExampleXxx` functions checked against their `// Output:` comment), as events
  whose `Action` is one of `run`, `pause`, `cont`, `pass`, `bench`, `fail`, `output`, `skip`: a
  failure and a test not run are different actions.
- **Python doctest.** `DocTestRunner.run` returns `TestResults(failed, attempted)` per docstring and
  reports each example through `report_success`, `report_failure` and
  `report_unexpected_exception`; an example skipped by the `# doctest: +SKIP` directive is not
  attempted. The directive is a trailing comment on the example's own line.
- **Sphinx and MyST.** `sphinx.ext.doctest` writes its results to `output.txt` as counts per document
  ("N tests, M failures"), apart from the rendered pages. MyST-NB keeps an execution record per
  notebook in its cache and renders it with the `nb-exec-table` directive, whose status column
  separates a notebook that ran clean, one that raised, and one that was not executed.
- **JUnit XML and TAP**, the usual CI formats, both separate pass, failure and skip (`<failure>`,
  `<skipped>`; `ok`, `not ok`, `# SKIP`).

Every one of these distinguishes "failed" from "not run", and none reduces an example's outcome to
a boolean. rustdoc's id-keyed `index` and Go's per-test events key results by a stable test name.

## Decisions

### D1: a verdict per example, in `yan test`'s own words

Each example's entry is an object `{"verdict": V}`, with `"panic"` added when V is `fail`, holding
the failure message `yan test` reports for it. V is one of `pass`, `fail`, `budget` (the step budget
ran out, R309) and `unchecked` (the verdict cache holds no verdict for the example's current code).
The first three are the verdict names and the `panic` field of `yan test --format json`, so one test
outcome has one representation across the machine outputs (practice 12).

Options weighed: (1) the verdict enum above (recommended); (2) a boolean `checked`, which merges a
failed example with one never run, the distinction every tool above keeps and the one an agent
needs (a failed example is wrong; an unchecked one is unknown); (3) adding `skipped`, which Yan has
no source for: R310 allows no per-fence flags, so a fence cannot ask to be skipped, and an example
`yan test` could not run (a hole, R309, or a fence that does not compile) has no cached verdict and
is `unchecked`.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1333

### D2: one `examples` map per module, keyed by test id

Each module of the index gets `examples`, a map from the test id `yan test` gives the example
(`m.f#ex1`, `m.f#fence1`, `m.T.f#fence2` for a method's doc, `m#fence1` for the module's doc) to its
D1 entry, covering every `ex` line and doc fence `yan test` numbers in the module, including fences
it cannot run. Keys are sorted, as every map of the index is.

Options weighed: (1) a map per module (recommended); (2) a list on each item, which leaves nowhere
to put the fences of the module's doc and of trait and impl methods, since the index has no entry
for a method; (3) a list of `{id, verdict}` objects, which says the same with more text and makes a
reader search for an id. The test id is the name `yan test` prints, takes with `--only` and keys its
cache by, so a reader can join the index with a test report or rerun one example; rustdoc's
id-keyed `index` is the same shape.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1333

### D3: doc index schema 5, additive

The index's `schema` goes from 4 to 5 and `examples` is the only change: no field is removed,
renamed or retyped. A reader of schema 4 that ignores unknown fields reads schema 5 unchanged, as
20.2's machine contract asks ("only by optional fields with a `schema` version"); a reader that
needs the verdicts checks `schema >= 5`. Earlier additive changes to this index bumped the same
integer (`yan doc --json` #2239 at 1; the HTML site #2282, facts and relations #2315, and the doc
index per position #2465 took it to 4). rustdoc bumps `format_version` the same way.

Options weighed: (1) bump and always emit (recommended); (2) emit `examples` only under a new flag,
which keeps schema 4 bytes for old readers but splits one index into two shapes and leaves the
default output, the one agents and tools read, without the verdicts; (3) a separate verdicts file,
which loses the join between an item and its examples that the index exists to give.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1333

### D4: read the verdict cache; run nothing

`yan doc --json`, `--agent` and the site read `.yan/cache/verdicts.json` and run no test, as the
site already does (R314, R315). A verdict counts only for the example's current code: the cache key
covers the elaborated hash, its dependencies and the toolchain (R19), so an edited example reads
`unchecked` until `yan test` runs again. Without a cache every example is `unchecked`, and nothing is
created. `--coverage` reads nothing.

Options weighed: (1) read the cache (recommended); (2) run the examples from `yan doc`, which makes
a documentation build as slow as the test suite, gives it the test handlers' effects and duplicates
`yan test`; (3) stamp verdicts into the index only under `yan test`, which leaves `yan doc` output
depending on which command ran last.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1333

### D5: the agent view marks what did not pass

The agent view holds `ex` lines but no fences (R312), so only `ex` lines are marked. When it is built
with the verdicts read, it opens with one line,
`# An ex line passed yan test unless marked fail, budget or unchecked.`, and an `ex` line whose
verdict is not `pass` ends in two spaces and a Yan Agent comment naming the verdict (`# fail`,
`# budget`, `# unchecked`), on the last line of a wrapped example. A passing line is unchanged.
The opening line is written only when the view shows at least one `ex` line.

Options weighed: (1) mark by exception with one key line (recommended); (2) mark every line,
`# pass` included; (3) a per-item count line. The view's layout is tuned by token cost (R312). On
`examples/tally/package` the view is 2,134 bytes with its four `ex` lines all unchecked (its tests
do not build on this toolchain yet, E017); the opening line and the blank line after it cost 71 bytes, and a mark 8 (`  # fail`) to 13
(`  # unchecked`).
With every example passing, option 1 costs the 71 bytes once and option 2 costs 8 bytes per `ex`
line, so option 1 is cheaper from nine `ex` lines on and its cost does not grow with the package;
option 3 cannot say which example failed. A trailing comment keeps the view valid Yan Agent text and
is where Python's doctest puts its per-example directives. Byte counts are measured; no token
count was taken, since the eval harness tokenizer is not run here.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1334

## Spec changes

18.9: the Outputs bullet (R312) gains the doc index's `examples` map and the agent view's marks
(R1333, R1334).

## Gaps

Found while measuring, filed as #2637: `ex` lines of Yan (`.yn`)
modules are not run by `yan test` and so always read `unchecked`; a fence that does not compile
leaves no verdict in the cache and reads `unchecked` rather than `fail`; guide-page fences have test
ids and verdicts but the JSON index has no guide pages to carry them.
