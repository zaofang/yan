# 0121: How a closure captures a `var`

- Status: accepted
- Research: #425 phase 2 (formal core); findings in Summary, main d4538a7, 2026-11-30
- Rows: R1587 (D1 to D3), R1596 (D4)

## Summary

4.6 opens with "A closure captures by copy at creation", and its next bullet forbids an escaping closure to capture "a `var` binding by reference", which only makes sense if a `var` is captured by reference. The second bullet lets a non-escaping closure "use any `var` of the enclosing scope", 6.4 says "a by-reference var capture is neither Send nor Sync" (R436), and RFC 0045 D6 (R903) says a lambda "captures locals by copy, `var` parameters `inout`". Yan Core has `fn [inout x]` (3, R446) with no prose on what it means. The implementations disagree:

- The elaborator lowers a `var` parameter as an `inout` capture and every other local as a `let` capture, but reports E406 for a returned closure that names any `var` local (`yn/fail/ownership/e406_escaping_captures_var.yn`, where the closure only reads `total`).
- The checker reports E406 only for an `inout` capture that escapes, checks no exclusivity through captures, and lets a closure body name locals its capture list leaves out.
- The interpreter copies every capture at creation and never writes one back, so an `inout` capture behaves as a snapshot.
- The native backend refuses `inout` captures.
- No run case pins what a call through an `inout` capture does.

This RFC fixes the meaning. The formal core (#425) models closures by it in phase 2. It changes no case; the rows and the cases that pin them land with the implementation (CASE WITH ROW).

## Decisions

### D1: the declaration decides, not the use

A closure captures a name according to how the name is declared, never according to what the closure body or the enclosing function does with it:

- A `let` binding, or a `let` or `sink` parameter, is captured by copy at creation, as 4.6 says today (bitwise for trivially copyable values; a heap-backed value needs `copy` or `share`, or is moved at last use).
- A `var` binding, or an `inout` parameter, is captured by reference: the closure reaches the binding itself, and so sees writes made before each call and makes writes the enclosing scope sees.

A program that wants a snapshot of a `var` names it: `let t = total` before the closure.

Options:

1. By declaration (recommended). One reading for every closure, decided where the name is declared; matches 4.6's escape bullet, 6.4, the elaborator's E406 and its existing case.
2. By use: a `var` the body writes is by reference, one it only reads is copied. The existing E406 case becomes legal, a later write in the enclosing function is silently not seen, and the reader must inspect the body to know which.
3. Always by copy (the letter of 4.6's first sentence and R903 for locals). `xs.each(x -> n += x)` updates a copy and the result is lost, against 4.6's second bullet.
4. A shared heap box for an escaping `var` capture (Swift). Two names then share mutable state, against the opening of section 4.

- Decision: accepted as recommended (Antonio, "any decision you need made, I accept. I accept all recommended, the most correct long-term options", message cmsg_01SJnkFw57Nxa3jfs4D1y1QnE6i3xEV1qHNXp9rzcuJfgE, 2026-11-30)
- Row: R1587

### D2: a by-reference capture is an `inout` borrow for the closure's live range

In Yan Core a by-reference capture is an `inout` capture, whether the body writes the name or only reads it. A closure with one is second-class under the view rule (4.5), with the captured places as its sources:

- It may be bound by `let`, called, and passed as a non-`sink` argument. Storing, returning, sending or passing it `sink` is E406, as today.
- From its creation to its last use it is an `inout` access to each captured place, so any other access to that place in that range, and any statement that uses the closure and also accesses the place (`f(clo, &x)` with `x` captured), is E402 (4.3). Overlap is decided as for any `inout` place.
- Its auto traits are as 6.4 says: neither Send nor Sync.

Options:

1. `inout` for the live range (recommended). The rule 4.5 already gives a `MutView` and a function result `from` an `inout` parameter: checked statically, nothing at run time, one representation of a borrow (practice 12).
2. A borrow only while the closure runs (Swift's dynamic exclusivity). Allows `inc(); print(count); inc()`, but between calls the access is invisible to the checker, so it needs run-time checks or reasoning about when an argument closure is called.
3. A shared (`let`) borrow when the body only reads. Accepts more programs, and needs a fourth Core convention. Deferred: it only relaxes D2, so it can be added later without breaking a program accepted now.

- Decision: accepted as recommended (Antonio, message cmsg_01SJnkFw57Nxa3jfs4D1y1QnE6i3xEV1qHNXp9rzcuJfgE, 2026-11-30)
- Row: R1587

### D3: what a call does

A call of the closure reads and writes the captured places themselves; inside the body a by-reference capture is a place like an `inout` parameter. Because D2 excludes every other access while the closure is live, this is equal to copying each place in at the start of the call and writing it back at the end, and a backend may do either. When the call fails, the place keeps the value the closure body last gave it, as an `inout` argument does (R765). A copy capture is read-only in the body, so every call sees the value captured at creation.

- Decision: accepted as recommended (Antonio, message cmsg_01SJnkFw57Nxa3jfs4D1y1QnE6i3xEV1qHNXp9rzcuJfgE, 2026-11-30)
- Row: R1587

### D4: a Yan Core capture list is complete

A Yan Core closure body may name only its parameters, its captures, its own bindings and top-level items. Naming any other local of the enclosing function is an error at the name, with a fix that adds the capture. Yan Agent and Yan infer the list by D1, so the error reaches a person only in hand-written Core, and an elaborator that drops a capture is caught by the checker instead of reading an unrelated binding.

Options:

1. Complete list, checked (recommended). The capture list is the closure's whole interface, which D2's exclusivity and the formal model rely on.
2. Implicit captures in Core too. The list becomes advisory, and two passes compute captures (against practice 12).

- Decision: accepted as recommended (Antonio, message cmsg_01SJnkFw57Nxa3jfs4D1y1QnE6i3xEV1qHNXp9rzcuJfgE, 2026-11-30)
- Row: R1596. A capability of the enclosing function is no capture: the closure's type names it in `uses`, and no list the elaborator writes holds one it only passes on

## Spec changes

4.6 (first sentence and the escape bullet restated by D1 and D2; D3 as a new bullet), 4.3 (a by-reference closure capture is an `inout` access for the closure's live range, by reference to 4.5), 3 (Core closures: the meaning of `let`, `inout` and `sink` captures, and D4), and the diagnostic catalogue for D4's new code. R903's "captures locals by copy" reads as `let` locals; a `var` local is by reference by D1.

Conformance cases, citing the new rows: a non-escaping closure that adds to a `var` local and one that adds to an `inout` parameter (run cases, checked on interpreter and native); a closure that only reads a `var` and sees a write made after its creation; a write inside a closure that fails, then read by the caller (R765); E402 for `f(clo, &x)` and for a read of `x` between the closure's creation and its last use; E406 for storing and for passing `sink` a closure that captures a `var` local; D4's error in a hand-written Core closure.

Implementation gaps are #2193.
