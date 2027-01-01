# 0131: Property test generators and the std.test property API

- Status: accepted (2027-01-01, under standing acceptance #2437)
- Research: this file (Prior art); issues #2196, #2249, #2265, #2275, #2279
- Rows: R1637 to R1640, with their conformance cases in the same PR (case with row, #1025)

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

- Decision: as recommended (2027-01-01). Both backends of `yan test` have run it since #2285.
- Row: R1637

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

- Decision: the table, with one change (2027-01-01). `filter` draws again when `p` fails, at most 100 times in a
  case, and only then discards it. Hypothesis retries a filter three times for the same reason: a filter that half
  the values pass would otherwise spend half the budget, and a test gives up after ten discards for each case. 100 is
  what a `where` clause has (R1628), so the two agree. The generators are Yan code (`std/gen.yn`) over one primitive,
  so every engine draws the same values from the same choices.
- Row: R1638

### D3: A default is the parameter's generator

In a property test (a `test_` function with value parameters), a parameter's default whose type is
`Gen[T]`, where the parameter's type is `T`, is that parameter's generator. Any other default is a fixed
value, as `gen.just(v)`. A parameter without a default uses `gen.any[T]()`. A `Gen[T]` default anywhere
else, or a `Gen[U]` default on a parameter of type `T` with `U` not `T`, is an error at check time.

Options weighed: a decorator (`@given(k=gen.ints(1, 8))`, Hypothesis) or the default. 18.4 already
chose the default; it keeps the generator next to the parameter and the test callable by hand with
explicit arguments.

Recommendation: as written.

- Decision: as recommended (2027-01-01). A default is evaluated for each case, so a helper function that returns a
  `Gen` works as one written in place. Two options for Yan Core were weighed: a default on a parameter, a new form in
  the grammar that every pass would have to carry for tests alone, or a function that the test names in an attribute.
  Chosen: the function, as `@cases` and `@replay` are attributes, and the reference in it makes the test's hash cover
  the generator.
- Row: R1639

### D4: Refinements generate by exact sampling

A newtype refinement in the 8.6 fragment over one integer variable is put in disjunctive normal form,
at most 8 disjuncts as 8.6 allows; each disjunct is an interval with a residue set modulo the lcm of its
`%` and `&` constants (capped at 2^16, beyond which the type has no generator). Generation draws a
disjunct, then an index into its members, so no case is rejected and shrinking moves toward the member
nearest zero. A predicate outside this shape, or with more variables (`len` included), has no generator
and the test reports so; 18.4's "without rejection" holds for every refinement that generates.

Recommendation: as written.

- Decision: the ranges exactly, the rest by drawing again (2027-01-01). Options: 1. the full normal form with residue
  sets, as recommended; 2. ranges from the comparisons with constants, and a draw that misses another condition is
  made again, at most 100 times (R1628); 3. drawing again alone, which gives up on `value == 123456789`. Chosen: 2.
  Comparisons are what makes a type narrow, and a condition like `value % 2 == 1` keeps enough of a range that a draw
  again costs nothing. It also serves every predicate, where 1 gives some types no generator. What 2 does not find
  is a residue as rare as `value % 1000003 == 7`, and the test then says that it gave up.
- Row: R1640

## Spec changes

18.4: R301 points to R1637 and gains the bullets of R1638 (the table of D2), R1639 and R1640. 3.5: `@draws` joins
the attributes of Yan Core (R1354). 10.1: a call may write its type arguments (R1641, #4462), which `gen.any[T]()`
needs.
