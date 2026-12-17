# 0199: What a link reads, and the errors a build of a file reports

- Status: accepted
- Research: rustc's error recovery (`ErrorGuaranteed` and `TyKind::Error`, which keep one root
  error from cascading), Cargo and `go build` (a crate or package with a syntax error in any file
  does not build), rust-analyzer (per-file diagnostics stay while another file does not parse),
  Swift's conformance lookup (a conformance is visible wherever its module is loaded, not only
  where it is imported); probes on branch head ca801d32 (main 4c92a992 plus #3798), 2026-12-17
  (#2785 items 1 and 4)
- Rows: filled in when numbered

## Summary

A module of a package is elaborated with the items it needs copied in from the other modules of
the package (RFC 0084 D4), and since #2781 and #3667 with every impl that gives a linked type its
methods (R1342), including an impl the trait's module writes for a type of a third module that
the linking module never names (#2785 item 1). The modules a link reads therefore include
modules nothing names. This RFC records which modules those are, what happens when one of them
does not parse, and which errors `yan run FILE`, `yan build FILE` and `yan check FILE` report
(#2785 item 4).

## Evidence

Probes, each a package with modules `main`, `shapes` (declares `R`), `traits` (declares `Size`
and writes `impl Size for shapes.R`) or `mid` and `sib` (`main` calls `mid.g`, which calls
`sib.f`), on ca801d32:

| Package | `yan run src/main.yn` | `yan check src/main.yn` |
|---|---|---|
| `main` names only `shapes.R` and calls `.size()` | prints the size on interp, cranelift and machine | clean |
| as above, `traits` does not parse | E200 at `main` only: no method `size` | E200 at `main` only |
| `sib` does not parse | E201 at `mid.g`, "expected `i64`, found Unit", then `sib`'s E102 and E100 twice each | E201 at `mid.g`, then `sib`'s errors once |
| `shapes` writes `impl traits.Size for R`, `traits` does not parse | E200 at `main` only | E200 at `main`, then `traits`' errors |

The first row is #2785 item 1, which #3667 fixed in the linker; it has no row and no
conformance case. The other rows are follow-on errors standing in for, or reported beside, the
error that causes them. In the second row the root cause is reported by no command that names
the file. In the third, `run` reports a type error at `mid.g` that `mid`'s own check does not
have, and each error of `sib` twice. In the fourth, `run` and `check FILE` disagree.

rustc keeps one cause one error: an expression whose type cannot be known has the error type,
and nothing that touches it reports again. Cargo and `go build` judge the whole crate or package,
so a file that does not parse fails every build of it. rust-analyzer still shows each file's own
diagnostics while another file does not parse.

## Decisions

### D1: an impl in its trait's module comes with its type

A concrete type has the methods of every impl written for it in the package (R1342), and an impl
is written in its trait's module or its type's (R1474). An impl in the trait's module for a type
of another module is therefore part of every link that holds the type, whether or not the
linking module names the trait's module, on every backend.

Options weighed: search only the modules that name the type's module (the issue's wording), or
every module of the package. Coherence makes the two select the same impls: an impl in its
trait's module for another module's type names that type's module. Searching every module needs
no index of which module names which, and a build already loads every module's front end. The
linker searches every module (#3667).

- Decision: every module's impls are searched for a linked type (standing acceptance, 2026-11-30,
  #2437; recorded 2026-12-17).
- Row: filled in when numbered

### D2: a module the impl search cannot read fails the build

The search for impls reads every module of the package. A module whose front end stopped cannot
be read, so which impls it holds is unknown. A run, build or check of a file whose link searched
it reports that module's errors and fails, as for a module the file names. The linking module
itself does not stop on it: its own diagnostics, such as the missing method, stay.

Options weighed: (a) as today, report only what the linking module sees, which hides the cause;
(b) stop every module of the package on any module that does not parse, which replaces every
file's diagnostics in an editor while one file is being typed (rust-analyzer keeps them); (c)
report the module in every build that searched it. (c) gives a build an outcome that does not
depend on text the toolchain could not read, as Cargo and `go build` do, and keeps an editor's
diagnostics per module.

- Decision: (c) (standing acceptance; recorded 2026-12-17).
- Row: filled in when numbered

### D3: a module that needs a module that does not parse stops with its errors

Before this RFC a module stopped with the errors of a module whose front end stopped only when it
named that module itself. A module the link reached through an item it copied was skipped
silently, so the copy was elaborated without the item it calls, and the checker reported a type
error at the copy (the third probe). The link now records each module it needs an item, impl or
alias of and cannot load, directly or through what it copies, and the linking module stops with
those modules' errors before it is elaborated. A module only the impl search could not read is
D2's, and does not stop it.

The rule is the one already in force for a named module, so no option beyond scope was weighed:
the probe shows the follow-on is a wrong statement (`mid.g` has no type error), and rustc's error
type exists to keep such statements out.

- Decision: a needed module that does not load stops the linking module with its errors (standing
  acceptance; recorded 2026-12-17).
- Row: filled in when numbered

### D4: `run` reports what `check FILE` reports, each error once

`yan run FILE`, `yan build FILE` and `yan debug FILE` stop on the file's errors and on those of
every module its link reads (D2, D3), as `yan check FILE` does, also when the file itself stops:
the fourth probe's `run` hid the cause that `check FILE` showed. Each error is reported once: an
error a module carries for another module, as in D3, gives way to that module's own report of it,
in `check FILE`, in a check of the whole package and in `run`.

- Decision: one set of errors for every command that builds a file, each error once (standing
  acceptance; recorded 2026-12-17).
- Row: filled in when numbered

## Spec changes

10.2 (D1) and 19.1 (D2 to D4).
