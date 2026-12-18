# 0201: No method miss beside a module the impl search could not read

- Status: accepted
- Research: rustc's error type (`TyKind::Error` and `ErrorGuaranteed`: once a cause is reported,
  uses of what it left unknown report nothing more), RFC 0199's probes; probe on main 5262a6b6,
  2026-12-18 (#3862, split from #3818 item 2)
- Rows: R1480 (D1)

## Summary

RFC 0199 D2 made a run, build or check of a file report the errors of a module the search for
impls could not read, and kept the linking module going so that an editor keeps its
diagnostics. That module still reported a method it found on no receiver, such as `E200 main:
no function size takes a shapes.R first` when the impl of `size` is in the module that does not
parse. The statement is one the toolchain cannot know: the method may be in the module it could
not read. This RFC amends D2 so that such a miss is not reported.

## Evidence

`conformance/cli/trait-module-that-does-not-parse-fails-the-run` on main 5262a6b6: `main` names
only `shapes.R` and calls `.size()`, whose impl is in `traits`, which does not parse. `yan run
src/main.yn` prints `traits`' E102 and E100 and, before them, the E200 at `main`. With `traits`
fixed the run prints `10`: the E200 had no cause in `main`. A miss with no unread module, such
as `.nosuch()` with `traits` parsing, is a real error and stays E200.

## Decisions

### D1: a method miss is not reported while the impl search could not read a module

When the search for impls (R1342, RFC 0199 D1) could not load a module, a method found on no
receiver (E200 for a type of the package, E203 for a std type) is a follow-on: the module stops
on it, as on any error, and does not report it. Every other diagnostic of the module stays, and
the build fails on the unread module's own errors (D2 of RFC 0199), so no build that the miss
would have failed succeeds.

An impl written in the unread module can be for any type, if the module declares its trait
(RFC 0198), so the rule covers every receiver, not only the types the search was for. A field
miss is outside it: a field comes from its type's declaration, never from an impl.

Options weighed: (a) as RFC 0199 D2, report the miss beside the cause, which states something
the toolchain cannot know and names the wrong place to fix; (b) stop the linking module with the
unread module's errors, as D3 does for a module it needs, which replaces every diagnostic of a
file in an editor while another file is being typed, the case D2 kept them for; (c) keep the
module's other diagnostics and drop only what the unread module may answer. (c) is rustc's rule:
one cause, one error, with the uses of what the cause left unknown silent.

- Decision: (c) (standing acceptance; recorded 2026-12-18).
- Row: R1480

## Spec changes

19.1: What a link reads.
