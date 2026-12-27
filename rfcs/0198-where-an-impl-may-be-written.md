# 0198: Where an impl may be written, and labels in another file

- Status: accepted
- Research: rustc's orphan and overlap checks (`rustc_hir_analysis::coherence::orphan`,
  `rustc_trait_selection::traits::specialize::report_conflicting_impls`, error codes E0117 and
  E0119), Rust RFC 1023 (rebalancing coherence) and RFC 2451 (re-rebalancing coherence), the Rust
  Reference "Orphan rules", LSP 3.17 `DiagnosticRelatedInformation`, SARIF 2.1.0
  `relatedLocations`; probes on main b7ad4ae2, 2026-12-17 (#2785 items 2 and 3)
- Rows: R1474 (D1 to D4), R1475 (D5); code E222

## Summary

10.2 says `impl Trait for Type` is legal only in the module that declares `Trait` or the one that
declares `Type`, but nothing enforces it (#2785 item 2). An impl in a third module is accepted
silently, or, since #2781 made a sibling module's impls visible, reported as E220 against the
trait's or the type's own impl. This RFC gives the misplaced impl its own error and settles how it
meets the overlap check, so one misplaced impl is one diagnostic. Separately, a diagnostic's label
is a span only, so a label at an item of another module (E220's "first implemented", E298's
"declared") has nowhere to point and is dropped (#2785 item 3). A label gains the file it is in.

## Evidence

Probes, each a package with modules `traits` (declares `Size`), `shapes` (declares `R` and
`Box[T]`) and `main`, on main b7ad4ae2:

| Written in `main` | `yan check` today |
|---|---|
| `impl traits.Size for traits.Q`, beside `traits`' own impl | E220 at `main`, no label (the first impl is in another file) |
| `impl traits.Size for int`, no other impl | nothing: accepted |
| `impl From[str] for int`, `impl Index[str] for shapes.R`, `impl[T] traits.Size for shapes.Box[T]` | nothing: accepted |
| `impl Size for shapes.R` in `traits` and `impl traits.Size for R` in `shapes` | E220 in each of the two files, each against the other, no label |

rustc's coherence has the same two parts. The orphan check (E0117) puts a trait impl in the crate
of its trait or of a local type. The overlap check (E0119) builds the specialization graph; when
an impl overlaps one of another crate and itself fails the orphan check, `report_conflicting_impls`
emits no E0119 (a delayed bug stands in for it), so the user sees the orphan error alone. An impl
that fails the orphan check still takes part in type checking, so its uses report nothing more.

## Decisions

### D1: a misplaced impl is an error at the impl

An impl written in a module that declares neither its trait nor the head type constructor of its
for-type is a new error, reported at the impl. Every form of impl is judged: plain, with
parameters, `From`, `Index`, `Drop` and the impls of other std traits. A std or built-in trait or
type (`From`, `Index`, `Drop`, `Eq`, `int`, `list[T]`, a tuple, `Option`, a std collection) is
declared by no module of the package. An alias is read through to the type it names, as rustc
reads an impl's self type, so an alias in the module over another module's type does not make the
impl legal. A note says where the impl may go: the trait's or the type's module when one is in the
package, else a newtype of the module over the type (rustc's E0117 help gives the same two ways
out).

Options weighed: keep 10.2's rule (the module of the trait or of the head type constructor), or
take Rust's covered-type rule (RFC 2451), which also allows `impl From[Local] for list[int]`
because a local type appears before any uncovered parameter. The covered-type rule exists so a
downstream crate can implement an upstream generic trait at its own types; in Yan the same is done
inside one package by writing the impl in the type's module, and method resolution (17.2, R1028)
looks for methods in the type's module first. 10.2's rule is kept as written; the covered-type
rule is a possible later extension and changes nothing decided here.

- Decision: new error at the impl for every impl form, judged by the head type constructor of the
  resolved for-type (standing acceptance, 2026-11-30, #2437; recorded 2026-12-17). The code is
  E222, beside E220 and E221: `rows.py next-code E2` answers E2100 because E299 is taken, so the
  first free code after the impl codes E220 and E221 was taken, as E232 and E233 were after E231.
- Row: R1474

### D2: unions and `dyn` types

A for-type that is a union of error types (8.1) has no head constructor. It belongs to the module
that declares every member, and to none when its members are in several modules. That keeps the
property the orphan rule exists for (RFC 1023: at most one place can write a given impl) and keeps
`impl From[ParseErr] for AppErr`, with `AppErr` the module's own union alias, legal (conformance
case `yag/fail/failure/e313_injection_and_from.yag`). A `dyn Trait` for-type belongs to the trait's
module, as Rust treats `dyn LocalTrait` as a local type.

- Decision: a union belongs to the module of all its members, a `dyn` type to its trait's module
  (standing acceptance; recorded 2026-12-17).
- Row: R1474

### D3: one misplaced impl, one diagnostic

A misplaced impl takes no part in the overlap check. It is never reported as E220 and never makes
another impl E220. When it overlaps an impl already registered, or names the same trait and type
at other arguments, it gives way: that impl stays the one methods resolve to. Otherwise it is
registered as any impl, so its methods resolve and its uses report nothing more. This follows
rustc: E0119 is suppressed for an impl that fails the orphan check against an impl of another
crate, and orphan-failing impls stay in type checking. R291 counts two diagnostics from one root
cause as a toolchain bug.

The judgement is made in each module for every impl in its link, so a misplaced impl that another
module's link copies in also gives way there; it is reported only by its own module's check, which
`yan run FILE` and `yan check FILE` include for every module they link (#2785 item 4). A body
written in the module being elaborated keeps the module's own home even when a copied impl has
the same declaration key, so a copied impl for one of the module's types does not make the
module's own impl read its own private fields as another module's (a probe of a misplaced impl in a
third module beside the type's own impl reported E290 at the own impl's body before this).

- Decision: as above (standing acceptance; recorded 2026-12-17).
- Row: R1474

### D4: two placed impls in two modules overlap once

Two impls in legal places can still overlap across modules: one in the trait's module for a type
of another module, one in the type's module. Each module's link copies the other's impl, so each
module reported E220, against each other. The overlap is now reported once, at the impl in the
trait's module, with the impl in the type's module as the first, labelled in its file (D5). The
type's module is the impl's primary home: the linker brings a type's impls with the type (17.2),
and method resolution looks in the type's module first (R1028). In rustc terms, the type's module
plays the upstream crate whose impl is "first", and the overlap is reported where the second impl
is written.

- Decision: E220 at the trait's module's impl, its label at the type's module's impl (standing
  acceptance; recorded 2026-12-17).
- Row: R1474

### D5: a label names its file when it is in another

A label (R290) gains an optional `file`: the file its span is in when that is not the diagnostic's
own file. It is absent otherwise, so every record a single file produces is unchanged. The line
form writes such a label `text at path:line:col` (R294 keeps `text at line:col` for the others).
Prose shows it under a `:::` location with an excerpt of that file, as rustc shows a secondary
span in another file, or at its location alone when the renderer does not have that file's text.
The language server sends it as related information at that file's URI, which is what LSP's
`DiagnosticRelatedInformation.location` is for (SARIF's `relatedLocations` carry a physical
location per entry the same way).

The elaborator works on one linked module, where a copied item's spans are `PULLED` lines down and
do not say which module they came from. A label at a copied item therefore carries the module the
linker recorded for that item (the one record of where items are declared), and the driver puts it
on that module's file and lines, as it does a copied diagnostic's main span. A copied label whose
module has no file is dropped. E220's "first implemented" and E298's "declared" are shown again for
an impl and a trait of another module.

- Decision: optional `file` on a label, set only for another file (standing acceptance; recorded
  2026-12-17).
- Row: R1475

## Spec changes

10.2 (the coherence bullet: D1 to D4), 18.2 (R290's `labels`: D5), 25 (the new code).
