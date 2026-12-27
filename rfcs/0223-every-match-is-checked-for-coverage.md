# 0223: Every `match` is checked for coverage

- Status: accepted (2026-12-26, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs below, at main `140699a7`, the
  spec's own rules on match coverage, and the coverage checks of Maranget, Rust, OCaml and Swift.
- Rows: R1545 (D1), R1546 (D2), R1547 (D3), with their conformance cases in the same PR (case
  with row, #1025).

## Summary

14.1 and 15.3 make a `match` that leaves a value unmatched E503, and 8.6 says how coverage is
decided (R606), but no part of the toolchain checked a `match` on a tuple, a record or a list
(#4329). Yan Core's check read only a sum, `Option` and `Result`; elaboration read only `bool`,
the scalars and open sums. Such a match passed `yan check`, and a value no case matched then
panicked `unreachable` (unguarded), ended the function without `ret` (guarded, at the end of a
body; E201 since RFC 0220), or skipped the match (guarded, mid-body). This RFC has Yan Core
check every `match` whose scrutinee's values it can name, with a witness in E503 (D1); says
which values elaboration decides and how a guarded case counts inside a tuple or record (D2);
and covers a list by its length, which also makes Yan's exhaustive slice patterns legal where
main rejects them (D3).

## Evidence

- **What main does.** Each program is checked with `yan check`, then run with `yan run` on the
  interpreter, at `140699a7`.

  | Program | `yan check` | run |
  | --- | --- | --- |
  | Yan Agent: guarded `match (a, b)`, `(0, y) if y > 0` and `(x, 0)` return, last statement (#4329) | 1, E201 | |
  | the same mid-body, cases assign | 0 | prints 0: `(5, 5)` skips the match |
  | the same unguarded | 0 | 101, `panic(unreachable)` |
  | Yan Agent: `match p` on a record, `Pt(x=0, y=y)` and `Pt(x=x, y=0)` | 0 | 101 |
  | Yan Agent: `match (a, b)` on `(int \| None, bool)`, `(None, True)` and `(Some(v), False)` | 0 | 101 |
  | Yan Agent: list, guarded cases `len(ys) > 2` and `len(ys) == 0`, mid-body | 0 | prints 0 for `[1]` |
  | Yan: guarded `match (a, b)` as above | 1, E201 | |
  | Yan: `match xs` with `[]` and `[x]` | 1, E201 | |
  | Yan: `match xs` with `[]` and `[x, ..]`, which covers every list | 1, E201 | |
  | Yan Agent: list, `len(ys) == 0` and `len(ys) >= 1`, which cover every list | 1, E201 | |
  | Yan Agent: `(None, True)`, `(None, False)`, `(Some(v), _) if v > 10`, `(Some(v), _)` | 1, E201 | |
  | Yan Core: `match` on `Tuple(i64, bool)` without `(_, true)`, on `i64` with one literal, on `bool` without `false` | 0 | 101 |

  The last four Yan rows and the two Yan Agent rows before them are exhaustive programs that main
  rejects: RFC 0220 D3 ends a guarded match with `unreachable` only where the match is known to be
  exhaustive, and nothing knew it of a tuple or a list.
- **Why.** `yan-check`'s `exhaustive` returned unless the scrutinee's type was a sum, though the
  usefulness check it calls (`cover.rs`, Maranget's algorithm) already read tuple, record and
  `bool` constructors. Elaboration raised E503 for `bool`, integers, strings, floats, chars,
  sized scalars and open sums, and wrote the covering `match` of R1368, the guarded match's
  unguarded cases with binders erased, only for a sum. Yan lowers a slice pattern to a binder and
  a guard on `len` (15.3), so a slice match was a match whose every case is guarded.
- **What the fix sees.** With the rules below, the conformance suite (2,463 cases) gives the same
  results as main, the 11 expected failures and no other, and `yan check` over the 238 `.yag`,
  `.yn` and `.yir` files under `selfhost/`, `examples/` and `crates/yan-std/lib` gives the same
  diagnostics as main on every file. No program in either set relies on a guard inside a tuple
  or record to cover a value.
- **The spec.** 14.1: "`match` must be exhaustive (E503)"; on scalars and strings `case _` is
  required unless the cases are provably exhaustive. 15.3: the same, "decided with guards as
  facts". 8.6 (R606): coverage is decided by the solver with each arm's patterns and guards as
  facts; "a guard outside the fragment counts as covering nothing"; E503 names a witness. R1540
  ends the loop of a guarded match on a tuple with `break`, "which a value no case matches
  takes", so it describes the code for a match 14.1 rejects.
- **Prior art.** Maranget, "Warnings for pattern matching" (JFP 17(3), 2007): a match is
  exhaustive when a row of wildcards is not useful against its rows, and algorithm I builds a
  witness from the same recursion; clauses with guards are left out of the matrix. Rust (E0004,
  "patterns `(i32::MIN..=-1_i32, _)` not covered") runs that algorithm on every scrutinee type,
  gives slices one constructor per length up to the longest pattern and one for every longer
  length, and never counts a guard ("match arms with guards don't count towards exhaustivity").
  OCaml (warning 8) prints a value as the witness, `(1, _)`, and ignores guarded clauses. Swift
  requires `default` on a tuple of `Int`s and ignores `where` clauses.

## Decisions

### D1: Yan Core checks every `match` whose values it can name

Options: (1) widen elaboration's E503 to tuples, records and lists; (2) have Yan Core's
coverage check read every scrutinee type, with a witness.

Option 1 would be a second coverage algorithm beside Yan Core's, for the same patterns (practice
12), and would leave hand-written Yan Core unchecked. Option 2 is chosen. Yan Core checks each
`match` on a named scrutinee with the usefulness algorithm over the values of its type: a sum,
`Option` and `Result` by their variants, a record or tuple as one constructor of its fields,
`bool` as `false` and `true`, a `List`, `View` or `MutView` by its lengths (each length up to one
past the longest fixed slice pattern and at least the longest prefix, and every longer length as
one), and an integer, float, char, string or `BigInt` as values no constructor names, which only
a wildcard or binder covers; a literal or range covers no value here. A type whose declaration
the module does not hold is not checked. On a sum, E503 names the variants left out, as today;
on any other type it names one pattern of values no arm matches, built by the same recursion: a
constructor's fields, a constructor no arm names, the integer nearest zero that no literal or
range matches where one appears, and a wildcard elsewhere, such as `(_, 1)` or
`Pt { x: 1, y: _ }`.

- Decision: standing acceptance (#2437), 2026-12-26
- Row: R1545

### D2: which values elaboration decides, and guards inside a tuple

Options: (1) count a guard as a fact wherever its binder sits, which needs the 8.6 solver over
the components of a tuple or record; (2) count guards as facts where the scrutinee itself is an
integer or a list (R606, D3), and have a guarded case cover nothing inside a tuple or record.

Option 1 has no implementation, no program in the corpus that needs it, and no precedent: Rust,
OCaml, Swift and Maranget's algorithm never count a guard. Option 2 is chosen, the rule R606
already applies to a sum's payload. A `match` on a sum, `Option`, `Result`, tuple, record or a
union of sums is decided by Yan Core (D1): unguarded, as the `match` it lowers to; guarded,
through the covering `match` of R1368, which elaboration now writes for a tuple and a record as
for a sum, so the loop ends with `unreachable` there too (amends R1540). Elaboration decides
every other type: `bool`, integers (R606), lists (D3), and any other type (a string, float,
char, sized scalar, `BigInt`, collection, type parameter, open sum), which only an unguarded
wildcard or binder covers: E503 "needs `case _`" otherwise. A scrutinee whose type is an error
already reported is not decided again.

- Decision: standing acceptance (#2437), 2026-12-26
- Row: R1546

### D3: a list is covered by its length

Options: (1) give a list no coverage but a catch-all; (2) cover a list by its length, with
guards that compare `len` of the case's binder or the scrutinee with an integer literal as facts,
as R606 does for an integer's value.

Option 1 rejects Yan's `[] -> ...` and `[x, ..] -> ...`, which 15.3 offers and which cover every
list. Option 2 is chosen, on the interval sets of R606's integer coverage: a case covers every
length when it is an unguarded wildcard or binder, the lengths its guard `len(x) <cmp> k` allows
when that is its guard, and none otherwise. Yan's slice patterns lower to exactly such guards, so
`[]` and `[x, ..]` cover every list, and the loop ends with `unreachable` (RFC 0220 D3). E503
names the shortest length no case covers; a case that can match no list left is W853.

- Decision: standing acceptance (#2437), 2026-12-26
- Row: R1547

## Spec changes

- 8.6: R606's paragraph says where guards count (D2), lists (D3) and the witness (D1).
- 14.1: the Match paragraph covers tuples, records, lists and every other type (D1, D2).
- 15.3: a list match is covered by length (D3).
- 16.5: R1368's covering `match` and `unreachable` ending on a tuple and a record (D2).

## Not in this RFC

- Raise does not read a tuple pattern back into Yan Agent ("not supported yet: raising this
  pattern"), on main as here, so `yan view --as yag` of the Yan Core of a tuple match fails.
- An integer, string or float literal inside a tuple covers nothing, so a tuple whose integer
  component is covered by literals and guards needs a wildcard there.
- The surface check that reports E201 in its own words (`falls_through` in `yan-elab`) still
  takes a `match` whose cases all return as never falling through; with D1 and D2 no such match
  that is not exhaustive reaches Yan Core.
