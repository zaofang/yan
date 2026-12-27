# 0233: Every `match` is checked for coverage

- Status: accepted (2026-12-27, under standing acceptance #2437); issue #4426
- Research: no study (no Claude Doc). The evidence is the runs below, on the #4422 fix
  (`yan check`, `yan run` on the interpreter and on Cranelift), the coverage rows (R1545,
  R1546), what both surfaces do with a `match` on a literal, and what Rust does.
- Rows: filled in when numbered, with the conformance cases in the same PR (case with row, #1025).

## Summary

R1545 checks coverage for "every `match` on a named scrutinee", and the checker read that as a
name whose binding records a type. A Yan Core scrutinee is an atom, a name or a literal, so a
`match` on a literal was never checked, and neither was one on a name a pattern binds, whose
binding had no type: a part of a `let` pattern, a whole arm pattern, an alternative of an
or-pattern, a slice element or rest. Each passes `yan check`, and both backends panic
`unreachable` when no arm matches. This RFC checks every `match` whose scrutinee's type is
known, a literal at its own type and a binder at the type of the part it binds (D1).

## Evidence

- **What the base does.** Yan Core, on the #4422 fix (native is Cranelift; a float or char
  literal pattern and a slice pattern are E017 there, a toolchain gap):

  | Scrutinee | Program | check | interpreter | native | this RFC |
  | --- | --- | --- | --- | --- | --- |
  | integer literal | `match 3 { 0 => .. }` | accepted | panic(unreachable) | panic(unreachable) | E503, does not handle `1` |
  | string literal | `match "a" { "b" => .. }` | accepted | panic(unreachable) | panic(unreachable) | E503, does not handle `_` |
  | float literal | `match 1.5 { 0.5 => .. }` | accepted | panic(unreachable) | E017 | E503, does not handle `_` |
  | `bool` literal | `match true { true => .. }` | accepted | 1 | 1 | E503, does not handle `false` |
  | `let` pattern part | `let (a, b): Tuple(i64, i64) = t`, `match a { 0 => .. }` | accepted | panic(unreachable) | panic(unreachable) | E503, does not handle `1` |
  | whole arm pattern | `match o { v => match v { Some { value: x } => .. } }` | accepted | panic(unreachable) | panic(unreachable) | E503, does not handle None |
  | or-pattern binder | `A { n: k } \| B { n: k } => match k { 0 => .. }` | accepted | panic(unreachable) | panic(unreachable) | E503, does not handle `1` |
  | slice element, rest | `[x, .. rest] => match x { 0 => .. }`, `match rest { [] => .. }` | accepted | panic(unreachable) | E017 | E503, does not handle `1`, `[_, ..]` |

  A binder of a constructor's field or a tuple's element in an arm was typed already, so
  `Some { value: x } => match x { 0 => .. }` was E503 on the base. A whole arm binder's
  untyped value also made its fields untyped generics: `v => match v { Some { value: x } =>
  { ret x } .. }` on an `Option[i64]` was E201 ("expected `i64`, found T"), and is accepted
  now.
- **The spec.** 14.1 says "Yan Core checks every `match` whose scrutinee's values it can name
  (8.6)", and R1558 makes each pattern of a `match` of its scrutinee's type part by part, so
  the type a binder has is the type of the part it binds. `yan_core::bindings::bind` computes
  it, and the interpreter, the optimizer, and the checker's loan and view passes read it; the
  checker's own binding walk left those four forms untyped. A literal with nothing to give it
  a type has its default one (`Literal::type_text`: an integer is `i64`, a float `f64`).
- **What the surfaces do.** Yan Agent's `match 3:` with `case 0:` is E503 ("this `match` on
  `int` needs `case _`"), and `match True:` with `case True:` is E503 on `bool`; Yan's
  `match 3` with `0 -> 1` is E503 on `int`. Both decide by the scrutinee's type, not its
  value, so the rule rejects no program either surface accepts.
- **Other languages.** Rust's `match 3 { 0 => {} }` is E0004 ("`i32::MIN..=-1_i32` and
  `1_i32..=i32::MAX` not covered") and `match true { true => {} }` is E0004 with `false` not
  covered: the usefulness check runs over the scrutinee's type, whatever the expression.

## Decisions

### D1: every `match` is checked, whatever its scrutinee

Yan Core checks a `match` for coverage by R1545 and R1546 whatever its scrutinee: a name,
whatever binds it, at its binding's type, where a name a pattern binds (a part of a `let`
pattern, a whole arm pattern, an alternative of an or-pattern, a slice element, or a slice's
rest) has the type of the part of the matched value it binds; and a literal at the type it has
where nothing else gives it one (an integer `i64`, a float `f64`, a string `Str`, a `char`, a
`bool`), decided by that type and not by the literal's value, so `match 3 { 0 => .. }` is E503
naming `1` and `match true { true => .. }` names `false`. A scrutinee whose type the module
cannot name, or whose binder has no known type, is not checked, as R1545 says.

Options weighed:

- (A) By type, through the one `uncovered` computation `match` and `let` use, with binder types
  from `yan_core::bindings::bind`, the computation every other pass reads. Rust and both
  surfaces decide by type. Chosen.
- (B) By value: fold a literal scrutinee and keep only the arm it selects, so `match 3 { 3 =>
  .. }` is covered. No row gives Yan Core constant folding in the checker, Rust and the
  surfaces do not do it, and the result would change with the literal's text. Rejected.
- (C) A new diagnostic for a literal scrutinee, as a lint on a `match` whose arm is fixed. It
  leaves the coverage hole for binders, and no surface writes such a `match`. Rejected.
- (D) Leave it. Both backends panic `unreachable`. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: filled in when numbered

## Spec changes

- 14.1, Match, after "Coverage of every type (R1545, R1546)": D1 (amends R1545).
