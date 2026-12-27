# 0205: Whose record a std name is in Yan Core

- Status: accepted (2026-12-24, under standing acceptance #2437; issue #4188)
- Research: no study. The evidence is the code analysis below, read at main `7ff5b886`
  (#4197 merged), and the runs of `crates/yan-cli/tests/std_declared_records.rs`.
- Rows: R1500 (D1, amends R1498), with its conformance cases in the same PR (case with row,
  #1025).

## Summary

Std declares records and sums in Yan (`EncodingError`, `TimeError`, `CliError`, `SysError`,
`ProcError`, `JsonError`, `CsvError`, `Error`, `FsError`, `OsStr`, `DirEntry`, `ReplayDiverged`,
`ZonedDateTime` and the rest), and elaboration declares the ones a module reaches in its Yan Core
as ordinary records under their bare names. A module may declare its own record of such a name
(R1274, R1417). Where it also reaches std's, R1498 already holds std's as the copy
`std.<module>.<name>` (#4110). Where it does not, Yan Core has one bare `EncodingError` and no
way to say whose it is, and native lowering and the interpreter gave it std's behaviour by its
name: `class EncodingError: note: str` and `f"{EncodingError(note='x')}"` was an internal error
on the interpreter, the machine, cranelift and `--ub`. This RFC makes R1498's copy total: a module
that declares a type by a std type's name holds std's copy whether or not it reaches it, so a bare
std name in Yan Core is std's only where no copy of it is declared, and every engine asks that
before it gives a record std's behaviour.

## Evidence

- **Where the bare name decides.** Native lowering keys std's behaviour on the record's name in
  `yan-mir/src/lower/show.rs` (`showable` and `show_body`: `ZonedDateTime`, `TimeError`,
  `CliError`, `SysError`, `ProcError`, `EncodingError`, `JsonError`, `CsvError`), `error.rs`
  (`Error`), `call.rs` (`FsError`, `OsStr`), `replay.rs` (`ReplayDiverged`) and `values.rs`
  (`DirEntry`, `OsStr`, `CliError`, `TimeError` and `ZonedDateTime` built under their bare names
  by `civil::std_type`). The interpreter erases types, so a value's record name is its type: the
  show arms of `yan-interp/src/prelude.rs`, `native.rs` (`Error`, `OsStr`), `vm.rs`
  (`ReplayDiverged`, `Timeout`, `Cancelled`, `SessionClosed`) and every std constructor name a
  value by the bare name, and `fails.rs` bared a copy's name to match them.
- **Two of those were wrong beside a copy too.** With a module's own `TimeError` and a call of
  `ZonedDateTime.parse`, native lowering built std's failure as the bare `TimeError` while the
  function failed with `std.time.TimeError`: E017 "`?` across error types" on the machine,
  cranelift and `--ub`; `fs.read_dir` and `cli.parse_args` beside a module's own `DirEntry` or
  `CliError` likewise. With a module's own `EncodingError` and `chr`, the interpreter showed the module's
  record through std's `show_error` and stopped at `unreachable!`.
- **What elaboration already knows.** `stdlib::shadow::of` decides the copies, `Globals::std_name`
  names a std type by them, and the elab sites that read `std_records` and `std_shadow`
  (`propagate.rs`, `arith.rs`, `std_calls.rs`, `ffi.rs`, `exports.rs`) are right. MIR already
  names a std type it builds by `std_name(module, name)`, its copy where declared (#4125, #4145).
  Only the engines' recognition sites and the copies of unreached std types were missing.
- **What Yan Core already marks.** R1351 marks a std trait's declaration `@std` and R1354 closes
  the attribute set. Nothing marks a std record or sum. R1498's `std.<module>.<name>` path is the
  one representation of a std type beside a module's own, and raise already leaves it out of Yan
  Agent and Yan (`std_copy` in `yan-hir/src/raise.rs`).
- **What existing output holds.** Two view cases print std records bare in Yan Core
  (`conformance/view/std_trait_time_yn_to_yir`, `std_trait_bound_yn_to_yir`), 12 hand-written
  `.yir` cases declare std records bare (`Cancelled`, `FsError`, `OsStr`, `DirEntry`) and lean on
  them being std's, and crate tests hold Yan Core text with bare std records. No existing view or
  hash case has a module type of a std name without std's beside it.

## Decisions

### D1: how Yan Core says whose a std-named record is

Options:

1. **Always spell std's types by their full path**, `std.encoding.EncodingError` in every module.
   One representation, and a bare name is always the module's. It rewrites every Yan Core that
   names a std type: both view cases, the `@std` trait declarations of the hand-written cases
   (whose signatures name `FsError` and `Cancelled` bare, as the std sources write them) and the
   Yan Agent that raise prints (`fs.FsError` for `FsError`). Breaks existing cases the lead owns.
2. **Mark std's declarations `@std`**, as R1351 marks std traits, checked against the std sources
   (E146). A bare record is the module's by default, which reads well in hand-written Yan Core.
   It widens R1354's closed set, gives a copy two marks of one fact (its path and the attribute,
   against practice 12), adds a line to the Yan Core of every program that uses a std record, and
   changes both view cases, which the lead owns. A hand-written case's bare `record FsError`
   would become the module's own beside its `@std trait Fs`.
3. **Mark the module's own type** of a std name. Changes only the programs this issue is about,
   but adds a second representation beside the copy path, and inverts R1274's default: the
   module's own type would need the mark.
4. **Make R1498's copy total.** A module that declares a type or variant by the name of a std
   class or sum holds std's copy `std.<module>.<name>` whether or not it reaches it, so the copy's
   path is std's type and a bare std name is std's only where no copy of it is declared. Every
   engine asks this, naming the std module of the type it asks about, before it gives a record
   std's behaviour, and a std value the interpreter makes carries the copy's path where the
   module declares one. No new attribute or diagnostic code; the one representation is R1498's path, and
   `yan_core::std_origin` computes the question once for every engine. Yan Core changes only
   where a module declares a type of a std name and does not reach std's: it gains the copy,
   which raise leaves out. Hand-written Yan Core that wants its own `EncodingError` beside no
   std use declares the copy too; a bare std name declared with other fields than std's is
   refused by native `show` with a diagnostic (E017), never shown from slots it lacks.

A known hole, for a follow-up issue: the Yan Core parser writes a copy's path as three
segments (`std`, `encoding`, `EncodingError`) where elaboration writes one, and raise (which reads
a record's last segment), MIR's type table and native layout do not read the three-segment form as
the copy. Elaborated Yan Core is unaffected; hand-written copies were already refused natively
("a compound type") before this RFC. The interpreter reads both forms (`std_origin::copy`).

Recommendation: option 4. It is the only option that keeps one representation, round-trips
through raise as R1498's copies already do, and leaves every existing Yan Core and conformance
output as it is: 2,324 cases on the interpreter, 2,309 passing and the 15 listed failures, and
870 difftest programs with 0 unexplained (main `7ff5b886` with this change, 2026-12-24). Options
1 and 2 need lead-owned case edits for no behavioural gain; option 3 adds a mark that R1498's path
already carries. Std holds one bare name in two modules (`chan.Full`, `actor.Full`), so a copy's
path does not say alone which bare name it hides: each engine names the std module it asks about,
as MIR's `std_name(module, name)` does.

- Decision: option 4, accepted under standing acceptance (#2437), 2026-12-24.
- Row: R1500.

## Spec changes

- 17.2, **Std signatures resolve in std**: a sentence for D1 after R1498's.
