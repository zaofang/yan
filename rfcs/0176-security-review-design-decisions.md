# 0176: Design follow-ups from the security review

- Status: accepted (decided under standing acceptance, #2437, 2026-12-10)
- Research: the security review of December 2026 and its fix PRs (#3185 to #3211), and the measurements and
  sources cited below (this file)
- Decision issue: #3279; implementation: #3280 (D1), #3281 (D2), #3282 (D3), #3283 (D4), #3284 (D5)
- Rows: R1434, R1439 to R1441, R1450, R1452, R1470

## Summary

The fixes for the December security review left five questions open because each needed a spec choice
rather than a mechanical fix. RFC 0173 decided the follow-ups from the review of those fixes; this RFC
decides the rest. Each takes the option that keeps one representation of a fact, fails loud, and keeps a
program's meaning the same on every backend. D1 to D3 change the capability model, so their PRs wait for
the lead's review; D4 and D5 merge on green.

## Decisions

### D1: two packages with one compatibility identity are an error

Package identity is (name, major) (19.1), and the lock holds one package per identity (R893, R894). A
workspace can still hold two, for example two members under one glob, or a member and a locked path
package, and nothing says which one module loading and the closure and ceiling check (19.2) use.

Options:
- A (chosen): report a duplicate identity on each of the `package.yag` files (a locked package on the root
  manifest), at resolution and at compile; every requirement resolves once, and loading and the closure
  check use that one edge set.
- B: a fixed tie-break used by both paths. It still picks a package silently.
- C: check only at `yan lock`. The compile-time graph check also covers an unlocked graph, so it would miss
  members added since the last lock.

- Decision: A. A new code in the E3 family, beside E334 and E335.
- Evidence: 19.1, R893, R894 and R1076 assume one package per identity; practice 12 (the edge is computed
  once) and practice 13; RFC 0084 D7 (a member binding "is an error, not a silent fall back"); Cargo
  refuses two workspace packages with one name.

### D2: a cluster group keeps its element type

`Group[A]` (9.6.1, R414) is one group per name in a view, but the runtime stores members by name only, so
two openings of one name at different `A` disagree about what the members are.

Options:
- A (chosen): the first `cluster.group[A](name)` in a view fixes the group's element type to the identity
  hash of `A` (R348); a later call with the same name and another element type panics with kind
  `contract`, naming both types, before any member is joined or returned, on every backend and on every
  node under `sim`.
- B: key groups by name and element type. A mismatch becomes two silent empty groups, and the existing case
  documents one group per name.
- C: unforgeable group values shared by passing them. The cleanest object-capability design, but it
  changes the frozen `cluster` interface (R419); a candidate for a later study.

- Decision: A. No new code: `contract` is in the closed kind list (R1338) and the interface is unchanged.
  Native channel handles are validated as in #3209.
- Evidence: design law 2; R975 (least authority); R406 (a type mismatch across the wire is a failure, not a
  conversion); Akka Typed service keys carry the element type
  (https://doc.akka.io/api/akka/current/akka/typed/internal/receptionist/DefaultServiceKey.html); Erlang
  `pg` is untyped and relies on dynamic typing (https://www.erlang.org/doc/apps/kernel/pg.html).

### D3: a recorder records only the handles it is given

7.6 says a program opts in to recording by binding the recording handler, and R672 says a handler written
in Yan reaches the host only through capabilities it is given. The shipped `record()` takes no argument
and records every later operation in the process, and `Recorder` is a plain record.

Options:
- A (chosen): `record(caps)` takes the capability handles it records, as `replay`'s `live` does (R1150);
  it records only operations performed through those handles and handlers bound from them; `Recorder` is
  an opaque runtime value; recording a whole run stays with `yan run --record`.
- B: keep `record()` and limit it to the caller's `uses` set. Names in `uses` do not show attenuation
  (`fs.only(..)`), so it records more than the caller holds.
- C: a dedicated tracing capability. One holder still sees every operation.

- Decision: A. An element that is not a capability handle is E201, as in R1150. Existing cases that call
  `record()` move to the new form in a lead-owned change listed in the implementing PR.
- Evidence: 7.6 and R672; design law 4 (capability use is visible where it happens); Miller, Yee and
  Shapiro, Capability Myths Demolished (2003, https://srl.cs.jhu.edu/pubs/SRL2003-02.pdf); Miller, Robust
  Composition (2006, ch. 9, http://www.erights.org/talks/thesis/): a caretaker or membrane sees only what
  passes through the references it wraps.

### D4: reified names follow 13.1, and Python export refuses invalid identifiers

13.1 fixes the shape of value and type names (E110, E112), and 16 lists the only places a foreign name may
enter a program; reflection is not one of them. The reifiers (17, std.meta) accept any string as a type,
variant or field name, and `yan export --python` writes names into Python source as they are.

Options:
- A (chosen): each reifier checks every declared name with the 13.1 rule for its kind (E112 for type and
  variant names, E110 for field names) at the reifier application; `yan export --python` refuses, as a
  tool failure, any identifier that is not a valid Python 3.12 identifier after keyword escaping.
- B: escape or mangle names in the exporter. The bad name still reaches canonical text, projection and the
  other backends.
- C: validate in the exporter only, which leaves the other surfaces open.

- Decision: A. No new code.
- Evidence: 13.1 and 16; laws 3 and 8 (one parse, canonical text); practice 12 (one name rule, checked by
  one function) and practice 13; protobuf restricts identifiers in its grammar before any generator runs
  (https://protobuf.dev/reference/protobuf/proto3-spec/); Python identifiers
  (https://docs.python.org/3/reference/lexical_analysis.html#identifiers).

### D5: the MIR definedness check is bounded

R1117 (I103) reads a local only where it is written on every path from the entry. The validator keeps a
full vector of locals for every reachable block, so its memory grows with blocks times locals, quadratic in
the size of a function; a standalone replica of the loop confirmed the growth. `yan view --as mir --check`
reads MIR files from users.

Options:
- A (chosen): one bitset per reachable block over only the locals some block reads before writing; charge
  reachable blocks times that domain against a fixed, overflow-checked budget before allocating; report a
  function over the budget with its own I code.
- B: a search per local over the blocks that do not write it. Memory is linear, time is not, so it needs
  the budget too.
- C: the budget alone, with the current vectors.

- Decision: A. The implementing PR records a callgrind figure on the MIR cases and the bench corpus and
  sets the budget well above the largest function the compiler generates there.
- Evidence: the replica measurement (not yan itself); practice 13; the shared work budget of
  #3210; rustc keeps one entry set per block over bit-set domains in its MIR dataflow
  (https://doc.rust-lang.org/stable/nightly-rustc/rustc_mir_dataflow/impls/type.MaybeUninitializedPlacesDomain.html).

## Spec changes

- D1: 19.1 (version selection), 25 (the new code).
- D2: 9.6.1, after R414.
- D3: 7.6, next to R305 and R1150; 17 (std.test).
- D4: 17 (std.meta), next to R941 and R1180; 17.8.
- D5: 22.4 next to R1117; 25.12 (the new code).
