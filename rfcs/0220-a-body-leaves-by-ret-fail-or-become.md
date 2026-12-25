# 0220: A body leaves by `ret`, `fail` or `become`

- Status: accepted (2026-12-25, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs below, at main `3d852352`, the
  spec's own rules on exits and join points, and the rule of Rust, Swift and the Cranelift IR.
- Rows: R1538 (D1), R1539 (D2), R1540 (D3), with their conformance cases in the same PR (case
  with row, #1025).

## Summary

The spec never said what happens when control reaches the end of a Yan Core function body.
`yan check` accepted such a body, the interpreter refused it when it got there ("not supported
yet: function body ended without `ret`") and Cranelift and machine code panicked `unreachable`
(#4309). No exit ran there, so the hand-back read of an `inout` parameter (R1528) did not either.
This RFC makes a path that reaches the end of a body E201, a `-> Unit` body included, and lets a
generator's and a test's body end there as an exit (D1); says which paths reach it, on the move
analysis' own control-flow graph, with a join point body going on where R764 says it does (D2);
and has elaboration end a guarded `match` that no value leaves unmatched with `unreachable`, so
the code it writes has no such path (D3).

## Evidence

- **What main does.** Each program is checked with `yan check`, then run with `yan run` on each
  backend, at `3d852352`.

  | Program | `yan check` | interp | cranelift | machine |
  | --- | --- | --- | --- | --- |
  | `take(inout xs)` moves `xs` into `eat(sink xs)` and ends, `-> Unit` (#4309) | 0 | 2, "function body ended without `ret`" | 101, `panic(unreachable)` | 101, `panic(unreachable)` |
  | `-> i64` body ending in `if c { ret 1 }` | 0 | 2, the same | 101 | 101 |
  | `-> Unit` body ending in a call | 0 | 2 | 101 | 101 |
  | a closure `-> i64` whose body ends in a `let` | 0 | 2 | 101 | 101 |
  | a join point that falls through, jumped to by the body's last statement | 0 | 2 | 101 | 101 |
  | `gen drain(inout xs)` moves `xs` and ends, never called | 0 | | | |
  | `loop 'l { if true {} else { break 'l } ... ret i ... }` as the last statement | 0 | prints 3 | prints 3 | prints 3 |
  | Yan Agent: a guarded `match` on a record whose last case `Pt(x, name=n)` returns | 0 | prints | prints | prints |
  | Yan Agent: a guarded `match` on a tuple, no case for `(5, 5)`, every case returns | 0 | 2 | 101 | 101 |

- **Why.** Nothing in `yan-check` asked whether a body's end is reachable: the move analysis
  joined the end of the walk to the exit without an exit's reads. The interpreter compiles the
  end of a body to an `unsupported` op and MIR lowering to an `unreachable` terminator, so a body
  whose end no path reaches costs nothing, and one that some path reaches fails differently on
  each engine (DL5).
- **What a check would see on main.** A check of the graph as main builds it, run over the
  conformance suite, std, selfhost and examples (3,223 files), flags 31 bodies in 27 files, every
  one of them a path no run takes:
  - 7 hand-written Yan Core cases (the four `jp_falls_through*.yir` and three E200 and E402
    cases) whose join point body falls through. The graph sent that body to the end of the block that declares
    it; R764 and the interpreter send it after the statement of the block that jumped to it, where
    these bodies go on to `ret ()`.
  - 3 elaborated `loop` and `while True` bodies (selfhost `core_lex.yn`, `props-front/reader.yn`,
    `chan_try_recv_match.yag`): elaboration writes `if true {} else { break 'l }` at the top of
    the loop, and the graph took the `else` arm.
  - 20 elaborated guarded `match` statements in 16 files, each the last statement of a function
    that returns on every case. Elaboration lowers one to a loop that tries each case and ends with a
    `break` out of it (R1368), which only a value that no case matches reaches; on a sum the
    covering `match` before it proves there is none, on the other types the cases do (an
    unguarded wildcard, binder or `Pt(x, name=n)`, or the integer coverage of R606).
  - 1 `test` item, whose body ends with `assert`.
  Generators are left out: `conformance/yir/pass/generators_and_stage0.yir` ends one with a
  `break`, which the suite takes as passing.
- **The spec.** 3.5's grammar has `ret Atom`, with no implicit return; elaboration writes
  `ret ()` at the end of every `-> Unit` body that does not end in an exit, and E201 ("`f` can
  reach its end without returning its `T`") where a surface body can fall off. 10.5: a generator
  "ends with `return`", while its Yan Core form ends where its body does. R764: a join point body
  that ends without an exit continues after the statement of its block that jumped to it. 14 and
  15: `match` must be exhaustive (E503).
- **Prior art.** Rust rejects a body whose end is reachable unless its type is `()`, where the
  end is an implicit `()`; its divergence analysis follows `loop` without `break`, `return` and
  calls of type `!`, not constant conditions, so a body ending in `if true { return 1 }` is a
  type error there. Swift rejects a missing return in a non-`Void` function ("missing return in
  global function expected to return 'Int'") from its control-flow analysis of SIL. The Cranelift IR has no implicit
  return: every block ends in a terminator, and a frontend writes `trap unreachable` where no
  path arrives. Yan Core is the explicit form both surfaces elaborate to, so an implicit end is
  a second, unchecked way to leave a body.

## Decisions

### D1: a path that reaches the end of a body is E201

Options: (1) make the end of a `-> Unit` body an implicit `ret ()` on every engine and the end
of any other body E201; (2) make a path that reaches the end of a function, method, `inst` or
closure body E201 whatever its return type; (3) leave it to the engines, as `unreachable`.

Option 3 is what main does, with three behaviours and no diagnostic (DL7). Option 1 adds an exit
no statement shows, which every engine, the hand-back of R1528 and the `ensures` checks at a
return (R1277) would each have to place; elaboration never relies on it, since it writes
`ret ()`. Option 2 is chosen. A path on which control reaches the end of the body is E201 at the
body's last statement, or at the function's name when the body is empty, and its message says to
end the path with `ret`, `ret ()` for `Unit`. The end of a generator's body ends its sequence, and
the end of a test's body passes the test: each may be reached, and each is an exit, so it hands
back the body's `inout` parameters as R1528's exits do, and one moved there is E401 at the body's
last statement. A join point body is not a body here: R764 says where it goes on (D2).

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1538

### D2: which paths reach it

Options: (1) a structural rule on statements, as `yan_core::bindings` uses for join point
scopes: the last statement must be an exit, an `if` with both arms ending in one, a `match` whose
arms all do; (2) the control-flow graph the move analysis builds for the body (4.2, RFC 0054),
corrected where it differs from Yan Core's semantics.

Option 1 rejects `loop 'l { ... ret ... }` without a `break` and a join point body that returns,
both common in elaborated code, unless it grows a loop and join point analysis of its own: a
second representation of the same flow (practice 12). Option 2 is chosen, with two corrections
to the graph, which the move analysis then shares. A join point body that ends without an exit
goes on after the statement of its block that jumped to it, and a jump from another join point's
body leaves that join point's continuation in place, as R764 and the interpreter have it; main
sent it to the end of the declaring block. An `if` or `comptime if` on a literal `true` or
`false` enters only the arm the literal selects; the other arm is still checked. Otherwise every
arm of an `if` and a `match` is entered, a `loop` is left by a `break` to it, `unreachable`,
`ret`, `fail` and `become` end a path, and a call never does, whatever its result type: write
`unreachable` after a call that does not return.

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1539

### D3: an exhaustive guarded `match` ends with `unreachable`

Options: (1) teach the checker which values each arm of a `match` leaves for the statements
after it, so it can see that the loop's final `break` is not reached; (2) have elaboration,
which knows the match is exhaustive, write `unreachable` there.

Option 1 is a path-sensitive analysis of values the checker has nowhere else. Option 2 is
chosen: it states in Yan Core what elaboration knows, as a Cranelift frontend writes
`trap unreachable`. The lowering of R1368 ends with `unreachable` in place of its final `break`
when the match is exhaustive by its cases: on a sum, `Option` or `Result` (the covering `match`
of R1368 checks it, E503), where an unguarded case matches every value, or where the `bool` and
integer coverage of R606 shows it. Otherwise it ends with the `break`, which a value no case
matches takes. A case matches every value when its pattern is a wildcard, a binder, an `as` of
one, or a record or tuple pattern of such patterns; this is the one notion of a catch-all case the
lowering has, so a case after an unguarded `Pt(x, name=n)` is W853 as one after `case _` is.
Raise reads either ending back as the guarded `match`.

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1540

## Spec changes

- 3.5: one rule after R764's, for D1 and D2.
- 4.1: R1528's exits include the end of a generator's or a test's body.
- 16.5: R1368's lowering ends with `unreachable` when the match is exhaustive (D3).
- 25.4: E201 names a Yan Core body that can reach its end.

## Not in this RFC

- Yan Agent accepts a `match` on a tuple, list or record that no case covers whole, which 14
  makes E503. Where it is the last statement of a function and every case returns, its end is
  now E201 in Yan Core's words at the `match`; elsewhere a value no case matches still skips it.
- The surface check that reports E201 in its own words (`falls_through` in `yan-elab`) takes a
  `match` whose cases all return as never falling through, exhaustive or not, so the Yan Core
  check reports that program instead.
- `yan_core::bindings::falls`, used for join point scopes, is a second, structural answer to
  whether a statement completes; it treats every `loop` as completing.
