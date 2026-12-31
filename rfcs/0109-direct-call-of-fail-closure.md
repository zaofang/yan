# 0109: A direct call of a failing closure

- Status: accepted
- Research: none; found under #2067 (item 3, surfaces)
- Rows: R1199, R1200

## Summary

A failing closure passed to a higher-order call is handled as part of that call: `else`, `try` and a `Result` binding see the callee's `fail` members then the closure's (R1173). Spec 4 says nothing about calling the closure itself, as in `f(x) else ..` or `let r: Result[int, E] = f(x)` where `f` is a closure value that uses `?` or `fail`. As reported on #2067 (comment of 2026-11-30, main 295b535), Yan Agent reads both as E201, while Yan Core accepts `try` on such a call since #2107. The surfaces disagree, and the spec cannot say which is right. This RFC decides it. It proposes no implementation.

## Decisions

### D1: a direct call is a fallible call

A call whose callee is a function value with a failure type is a fallible call exactly as a call of a named function with `fail E`: `?`, `else`, `else e -> h`, `try` and a `Result` binding all apply, with the same injection and `From` rules (E310, E313) and the same reification rule (a bare call outside those places is an error asking for `?` or `else`). The failure type is the one the function value carries.

Options weighed:

1. A direct call is a fallible call (recommended). The function type already carries `fail(E)` in Yan Agent (`Callable[[...], T, fail(E)]`), so the call is fallible by its type, and the rule that `x` is "a fallible call or a `Result` value" already covers it. One rule for named functions, methods and values; Core and the surfaces agree with what #2107 made native accept.
2. Keep E201: a failing closure may only be handled by passing it to a higher-order function, as R1173 says. No spec change, but the same body handled through a wrapper function works and called directly does not, with no reason a user can see.
3. Allow `?` only. Propagation works, handling does not, and a failing closure is the one fallible call that cannot be handled in place.

- Decision: accepted as recommended (Antonio, "Accept everything", message cmsg_014jqsmRQfVdtFkGwF8cBScEVAFTMN4xkv9hyiNT6k3ajE, 2026-11-30)
- Row: pending

### D2: the failure type of a closure value

The failure type of a closure literal is fixed at the literal: written in its type (`fail(E)` or a union) when it escapes or is stored, inferred from its body (the members its `?` and `fail` raise, as a set per the union-identity rule of RFC 0108) when it is passed to a non-escaping parameter or bound by `let` and only called in the same scope. A direct call uses that type. The type is not taken from the caller: this is the same fix as R1173's, applied to a call of the closure instead of a call that takes it.

Options weighed:

1. Own inferred type for a non-escaping closure, written type otherwise (recommended). Matches the rule that Yan Agent spells every escaping type and lets the elaborator infer where nothing can observe the difference.
2. Always the enclosing function's `fail` (today's behavior for `?` inside the closure, #2064 option 1 replaced it for the higher-order call). A handled call in a function without `fail` stays refused; this is the hole #2067 item 1 closed for one shape only.
3. Always written, never inferred. Safe and explicit, but contradicts "A non-escaping closure argument may use `?`" with no annotation needed.

- Decision: accepted as recommended (Antonio, "Accept everything", message cmsg_014jqsmRQfVdtFkGwF8cBScEVAFTMN4xkv9hyiNT6k3ajE, 2026-11-30)
- Row: pending

### D3: relation to R1173

R1173 stays: a higher-order call sees the callee's members then the closure's. D1 is the same fact seen from the closure: calling it directly sees the closure's members only. A closure that is both passed and called inside the callee is monomorphized per closure, so the callee's own direct call of its parameter is a call under D1 whose failure type is the closure's, which is why the callee needs no annotation.

Options weighed:

1. State D1 and R1173 as two views of one rule in 4.6 (recommended). The reader finds one description of where a closure's failure goes.
2. Leave R1173 and add D1 as an unrelated sentence. Smaller edit, but the two rules can drift.

- Decision: accepted as recommended (Antonio, "Accept everything", message cmsg_014jqsmRQfVdtFkGwF8cBScEVAFTMN4xkv9hyiNT6k3ajE, 2026-11-30)
- Row: pending

## Spec changes

- 4.6, the fail-transparent paragraph: D1 and D2 added after R1173, with D3 as the sentence tying them.
- 14.1: the list of fallible-call forms names a call of a function value with a failure type.
- 25: no new code; E201 for these two forms is removed from the places that list it.
- Conformance: Yan Agent cases for `f(x) else`, `f(x) else e -> h`, `try f(x)` and a `Result` binding on a closure parameter and on a local closure, each in a function without `fail`; a case that the unhandled call still errors.
