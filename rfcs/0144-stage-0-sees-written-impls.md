# 0144: Stage 0 sees written impls

- Status: accepted
- Research: #2320 item 5 (#2102 item 18), probes in #2320 on main 442176f
- Rows: R1272, R1273

## Summary

RFC 0110 D1 lets stage-0 code call a method of a derived impl. A written impl was left out: an attribute function that calls `P(v: 1).name_of()` of a written `impl Named for P` loses its declarations with no diagnostic, and the same call through a bound is E017 with no position. Nothing in 10.4 says a written impl is different from a derived one, and stage 0 is "checked Yan Core on the abstract machine". This RFC makes the two the same.

## Decisions

### D1: a stage-0 run sees the written impls of the types it reaches

Recommended: stage-0 code (a type function, an attribute function, a `#for` sequence, a `derived` body's stage-0 function) sees every written impl whose for-type the run reaches, and every impl for a type that is not a declaration of the package (`impl Tr for int`). A method of it is callable as at run time: directly, through a bound, as a trait default, and for an impl with parameters (`impl[T: Named] Named for Box[T]`). A run reaches an impl by its for-type because a method call names neither the impl nor its trait. Alternatives: reach an impl only when the run names its trait (rejected: `p.name_of()` names no trait, so the direct call would stay broken); keep stage 0 to derived impls and make the written call a diagnostic (rejected: the same method would run or not by how its impl was produced, which no user can predict).

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1272

### D2: a method the run's view cannot hold stops only a run that calls it

An impl comes with its type, so a run now holds methods it never calls. Two kinds cannot be held: a method that names an item an application generates (a run sees no generated item, 10.4), and a method that does what stage 0 rejects (E268). Recommended: neither stops a run that does not call it. A run that calls one is refused at the stage-0 use with that method's own diagnostic (the E200 of the missing name; E268 for a rejected construct), the method as a label. A run inside a method of a written impl (the sequence of its `#for`) holds that impl as stubs, as RFC 0110 D2 does for a derive: calling one of its methods is E339 at the stage-0 use. Alternatives: refuse any run that reaches such an impl (rejected: `@sized type Tag` beside `impl Named for Tag` whose method reads the generated constant is ordinary code and worked before D1); drop the method silently (rejected: practice 13).

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1273

## Spec changes

10.4 gains a paragraph on impls at stage 0 beside R1197. Known holes are numbered in #2320: a capability-using method called at stage 0 from a function with inferred `uses` is E017 with no position, not E268.
