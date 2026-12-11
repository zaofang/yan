# 0182: Resolved type names reach every pass

- Status: draft
- Research: the joint review of #3292 items 29, 30 and 34 (issue comment of 2026-12-11), and the spec,
  RFCs and code cited below (this file)
- Rows: filled in when accepted

## Summary

Elaboration already decides which type a written name means: a type the module declares hides a std
type of that name (R1274, RFC 0146 D1), and `yan-elab` resolves the two to different types. The Yan Core
text it writes then spells both with the same bare name, so the checker and MIR decide again, each in
its own way. MIR chooses std behaviour by bare name at about thirty sites, including the capability
test, and keys its records by last name segment; the checker compares types by their written text. The
result is three bugs with one cause (#3292 items 29, 30 and 34), and a second and third copy of one fact,
which DL6 forbids. This RFC makes the resolved name part of Yan Core, so every later pass reads one
answer. D1 gives every std type that a pass treats specially one module path and writes that path in
Yan Core. D2 settles whether a declared `Str` hides the built-in string. D3 settles how item hashes read
the new spelling.

**Hold.** D1 changes how MIR's capability test identifies a capability type (`is_capability`). The PR
that applies D1 to that test waits for the lead's review, as every capability change does. The other
parts merge on green once this RFC is accepted.

## Decisions

### D1: one module path per std type, written in Yan Core

Today the types MIR names include some declared in a std module (`SysError` in `core.ffi`, `Error` and
`Stopped` in `alloc.error`, `FsError` in `std.fs`, `ProcError` in `std.proc`, `CliError` in `std.cli`,
`OsStr` in `alloc.encoding`, `ReplayDiverged` in `std.test`) and some declared nowhere: `Secret`,
`Command`, `Duration`, `Instant`, `TimeZone`, the civil time types, `SortedMap` and `SortedSet` exist only
as MIR's hard-coded knowledge or as a constructor function. With no declaration there is no path to
compare against, so MIR compares names.

Options:
- A (recommended): every std type that a pass treats specially is declared in exactly one std module,
  extending the R475 list of declaring modules, and elaboration writes a resolved std type in Yan Core by
  that full path (for example `std.env.Secret`; the module for each type is chosen in the PR that
  declares it). A type the module declares keeps its written name. Passes after
  elaboration key types by full path: MIR's record and sum tables, its std-behaviour sites and the
  capability test, and the checker's literal and ownership checks. Projection to Yan Agent and Yan prints
  the shortest name that resolves to the same type, so source a person reads does not change.
- B: keep the Yan Core text and pass a side table of resolved identities from elaboration to the later
  passes. The text would no longer say which type it means, so Yan Core read back from its printing
  would lose the distinction, and every reader of Yan Core would need the table as well.
- C: qualify the module's own types instead of std's. Every user program's Yan Core text would change,
  where A changes only references to the few std types that passes treat specially.

A is the DL6 shape: the fact is computed once, by elaboration, and every pass reads the same
representation. It matches what a stage-0 `Type` already is, "a nominal path with its type arguments"
(R939, spec 10), and it fixes item 29 (std behaviour chosen by name) and item 30 (records keyed by last segment).

- Decision: (pending)
- Row: (on acceptance)

### D2: a declared `Str` hides the built-in string

R1274 says a declared type hides a std type of the same name, but the built-in type words (`Str`,
`Bytes`, the scalars, `List`, `Map` and the rest) are grammar terminals of Yan Core (the `Type`
production of 3), and no row says whether a module's `record Str` hides the built-in one. The checker treats
`Str` in a signature as the built-in string, so a string literal returned there type-checks, while MIR
lays out the module's record (item 34).

Options:
- A (recommended): R1274 covers every type name, the built-in type words included. A declared `Str`
  hides the built-in string in that module, and the built-in stays reachable by its declaring module
  path (R475, `std.text`). A string literal has the built-in type, so returning one where the module's
  `Str` is expected is E201. This is the rule R1417 (RFC 0173 D3) already applies to `Ref`, `View`,
  `MutView` and `StrView`, which are also built-in words of Yan Core, and the one order RFC 0146 D1 chose.
- B: reserve the built-in type words, so a declaration with one of those names is an error. RFC 0146
  rejected this for std types because it breaks programs that were legal, and R1417 moved the other way
  for `Ref` and the view types the day before this RFC. It would also leave the language with two rules,
  one for built-in words and one for other std names.
- C: leave the checker and MIR as they are and document the difference. This keeps two answers to one
  question, against DL6 and fail-loud (practice 13).

- Decision: (pending)
- Row: (on acceptance)

### D3: item hashes read std references by module path

An item's hash replaces references to items of its own module by their hashes and keeps other
references as written (3.6; `yan-core/src/hash.rs` records this as an open spec question). Under D1 a
std reference is written by its full path, so the written form and the identity agree.

Options:
- A (recommended): a reference to a std type is hashed by its module path from D1. Two spellings of one
  std type hash the same, and a module's own type of that name hashes by its content as before. Items
  that refer to a std type that passes treat specially change hash once, when D1 lands. The change goes
  in that PR's notes, and the identity hash used for provenance, patch bases and spec freeze (R348)
  moves with it.
- B: hash the text exactly as written, keeping today's rule. Then whether a program wrote `Secret` or
  `std.env.Secret` changes its hash, even though both mean one type, so the hash would follow spelling
  rather than identity.

- Decision: (pending)
- Row: (on acceptance)

## Spec changes

- 17.2: extend the R475 list with a declaring module for each std type of D1; R1274 covers built-in type
  words (D2).
- 3: a resolved std type is written by its module path in Yan Core (D1).
- 3.6: a reference to a std type is hashed by its module path (D3), closing the open question in
  `hash.rs`.
- 4.2 and 4.7: R1417's sentence on `View`, `MutView` and `StrView` becomes a case of the D2 rule.

Each row lands with its conformance case in the implementing PR (CASE WITH ROW). Cases to add: a module
`record Secret` prints as the record, not as `Secret(***)` (item 29); a module that declares a bare and a
qualified type of one name keeps both (item 30); a module `record Str` makes a returned string literal
E201 (item 34).

## Implementation plan

1. Declare the std types of D1 that have no declaration yet, each in one std module.
2. Elaboration writes resolved std types by path; projection prints the shortest name (D1).
3. MIR and the checker key types by full path, replacing the name checks and the last-segment tables.
   The change to `is_capability` goes in its own PR, held for the lead's review.
4. Hashing reads the path (D3), with the hash move noted in the PR.
