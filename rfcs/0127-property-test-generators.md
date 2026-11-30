# 0127: Property test generators and the std.test property API

- Status: draft
- Research: this file (Prior art); issues #2196, #2249, #2265, #2275, #2279
- Rows: filled in when accepted

## Summary

R301 (18.4) names `assume(c)`, `target(score)`, `note(v)` and parameter defaults as generators
(`k: int = gen.ints(1, 8)`) but gives no signatures and no `gen` API. The interpreter now runs
property tests with integrated shrinking (#2252), `assume` and `note` (#2269), and `target` (#2285).
This RFC fixes the std signatures those PRs chose, defines `Gen[T]` and a small `gen` module, says how a
default becomes a generator, and how a refinement generates without rejection.

## Prior art

- Hypothesis (MacIver, Hatfield-Dodds et al., JOSS 2019; MacIver and Donaldson, "Test-Case Reduction via
  Test-Case Generation", ECOOP 2020): generators are strategies that read a choice sequence; shrinking
  works on the sequence, so every generator, including `map` and `filter`, shrinks with no user code.
  `assume`, `note` and `target` (Löscher and Sagonas, "Targeted property-based testing", ISSTA 2017) are
  free functions; strategies are `integers(min, max)`, `floats`, `text`, `lists(s, min_size, max_size)`,
  `sampled_from`, `just`, `one_of`, `builds`, with `.map`, `.filter` and `.flatmap`.
- QuickCheck (Claessen and Hughes, ICFP 2000): `Gen a` as a monad, `Arbitrary` per type, shrinking a
  separate function per type. Separate shrinkers break under `map` and are the main cost Hypothesis
  removed.
- Hedgehog and proptest: integrated shrinking through trees; ranges shrink toward an origin, by default
  the bound nearest zero.
- pytest with Hypothesis: `@given(k=st.integers(1, 8))`; parameters stay ordinary Python parameters.

Yan already draws every value from a choice sequence (#2252), so the Hypothesis model costs nothing
more: each `gen` function is a reader of that sequence.

## Decisions

### D1: `assume`, `note` and `target` in `std.test`

`assume(condition: bool) -> None`, `note[T](value: T) -> None` and `target(score: float) -> None`,
in `std.test`, in scope in tests without an import.

- `assume(False)` in a property case discards the case; more than 10 times the case budget in discards
  fails the test ("gave up"). Outside a property test it panics with kind `assert`: no new panic kind.
- `note(v)` writes `show(v)` to the test's output, which is shown only when the test fails, and only for
  the reported (shrunk) case. Outside a test it prints nothing. No `Show` bound: every value has `show`.
- `target(score)` keeps the case's highest score. A non-finite score in a case is a `contract` panic.
  Once a test calls it, half the budget is random and half climbs from the best case. Outside a property
  test it does nothing. Hypothesis's optional `label` is left out until a second score is needed.

Recommendation: as written; it is what #2269 and #2285 implement.

- Decision:
- Row:

### D2: `Gen[T]` and the `gen` module

`Gen[T]` is an opaque std type: a reader of the choice sequence that yields a `T`. `std.test.gen` is in
scope in tests as `gen`. Functions, each shrinking toward its simplest value:

| Function | Yields | Shrinks toward |
| --- | --- | --- |
| `gen.any[T]()` | the derived generator of `T` (R301) | as today |
| `gen.ints(lo: int, hi: int)` | an int in `lo..=hi`; `lo > hi` is a `contract` panic | the bound nearest zero, or zero inside |
| `gen.floats(lo: float, hi: float)` | a finite float in `[lo, hi]` | the point nearest zero |
| `gen.text(alphabet: str = "", min_len: int = 0, max_len: int = 32)` | a `str` of chars from `alphabet` (all chars when empty) | shorter, then earlier chars |
| `gen.lists[T](of: Gen[T], min_len: int = 0, max_len: int = 32)` | a list | shorter, then smaller elements |
| `gen.sampled[T](xs: list[T])` | an element of `xs`; empty is a `contract` panic | earlier elements |
| `gen.just[T](v: T)` | `v` | — |
| `g.map[U](f: (T) -> U)` | `f` of `g`'s value | through `g` |
| `g.filter(p: (T) -> bool)` | a value of `g` with `p`; a miss discards the case | through `g` |

Options weighed: a full Hypothesis-sized surface (`one_of`, `builds`, `flatmap`, `dicts`, `sets`, dates)
now, or this core. The core covers the cases in the 18.4 example and the issues; `any[T]` already builds
records and sums. More functions are additions under later rows.

Recommendation: the table above.

- Decision:
- Row:

### D3: A default is the parameter's generator

In a property test (a `test_` function with value parameters), a parameter's default whose type is
`Gen[T]`, where the parameter's type is `T`, is that parameter's generator. Any other default is a fixed
value, as `gen.just(v)`. A parameter without a default uses `gen.any[T]()`. A `Gen[T]` default anywhere
else, or a `Gen[U]` default on a parameter of type `T` with `U` not `T`, is an error at check time.

Options weighed: a decorator (`@given(k=gen.ints(1, 8))`, Hypothesis) or the default. 18.4 already
chose the default; it keeps the generator next to the parameter and the test callable by hand with
explicit arguments.

Recommendation: as written.

- Decision:
- Row:

### D4: Refinements generate by exact sampling

A newtype refinement in the 8.6 fragment over one integer variable is put in disjunctive normal form,
at most 8 disjuncts as 8.6 allows; each disjunct is an interval with a residue set modulo the lcm of its
`%` and `&` constants (capped at 2^16, beyond which the type has no generator). Generation draws a
disjunct, then an index into its members, so no case is rejected and shrinking moves toward the member
nearest zero. A predicate outside this shape, or with more variables (`len` included), has no generator
and the test reports so; 18.4's "without rejection" holds for every refinement that generates.

This waits on the elaborator: `type N = newtype[T] where ...` is E017 today.

Recommendation: as written.

- Decision:
- Row:

## Spec changes

18.4 R301 gains the signatures of D1, the table of D2 (or a pointer to `std.test.gen` in the std
reference), the rule of D3 with its diagnostic, and the procedure of D4.
