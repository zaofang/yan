# 0102: `replay(..., live:)` names capability handles

- Status: accepted
- Research: #1985 (item 3, native record/replay slice B gaps); builds on RFC 0101
- Rows: pending

## Summary

`replay(trace, live: [...])` takes `list[str]`, and `live` is ignored on both backends. A program that writes `live: [metrics]` gets E201, and a string names a capability the checker cannot tie to a binding. This RFC makes `live` a list of capability handles, so the names resolve like any other capability use, and fixes what live means at run time on both backends.

## Decisions

### D1: the parameter is a list of capability handles

`live: [metrics, log]` names handles in scope. Each must be of an `@output_only` capability (RFC 0101); any other is E316, now reported at the handle's type instead of a string. A string element is E201. The handle is the binding the operation would use outside the `with`, so the check needs no registry of names.

Options weighed:

1. Handles (chosen). Type-checks, resolves through scope, and a user capability qualifies by its declaration.
2. Keep `list[str]` and resolve names at run time. A typo is a run-time failure, the checker needs a name table, and a handle cannot be shadowed correctly.
3. A marker per `replay` call site. A second representation of the same fact.

- Decision: accepted (Antonio, card cmsg_014jqsmRQfVdtFkGwF8cBScEFV7Kd5u2AsCoYyhrwkvSNS, option A, 2026-11-29)
- Row: pending

### D2: live semantics under `replay`

An operation of a capability named in `live` runs on that handle and consumes no trace entry; the trace holds none for it either, because the recorder logs an operation once, under the handler that ran it. A capability not named in `live` replays from the trace as today. Both backends apply the same rule per operation, so a trace that replays on one replays on the other.

- Decision: accepted (Antonio, card cmsg_014jqsmRQfVdtFkGwF8cBScEFV7Kd5u2AsCoYyhrwkvSNS, option A, 2026-11-29)
- Row: pending

## Spec changes

Section 7.6: the signature of `replay` and the live rule. Section 10.5: E316 reads the handle's capability, E201 for a string element. Conformance: the existing `output_only_live` and `e316_replay_live_*` cases move to handle syntax in a lead-owned PR.
