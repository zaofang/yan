# 0245: What a contract reaches has no effect

- Status: accepted (2026-12-31, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs of #4790, the spec's own rules on
  function values and operators, and what SPARK, Dafny, Eiffel, C++ and Rust do.
- Rows: R1602 (D1), R1603 (D2), R1604 (D3), with their conformance cases in the same PR (case with
  row, #1025).

## Summary

RFC 0244 looks at what a contract's own call passes. Some effects are not seen there: a change of an
`Atomic` or a `Mutex`, which take `self` as `let`, a write through a `Ptr`, and a call of a function
value or of a trait's function that does either. Each makes a release build differ from a debug build.
This RFC looks at what a contract reaches, and gives each error to the code that brings the effect.

## Evidence

- **What main does (#4790).** With `pre counted(hits)` and `post counted(hits)`, where `counted` adds 1
  to an `Atomic`, the count is 2 in a debug build and 1 in a release build; so it is for a `Mutex`
  and for a `Ptr`. A contract that calls a closure which prints prints twice and once.
- **What bounds the search.** A top-level value never has interior mutability (R1323), and a contract
  passes no capability but `alloc` (R1600). So a function that a contract calls reaches something that
  outlives it only through an argument, or through a pointer that it makes from a number.
- **What programs do.** Of the 3,481 programs in `conformance/` and `examples/`, ten have a contract that
  calls or passes on a function value, and none has a contract with an effect.
- **Prior art.** SPARK refuses a contract that calls a function with side effects, and marks a function
  that reads volatile state (`Volatile_Function`), so the fact is on the function and not on the call.
  Dafny's function values are pure, and one that reads the heap says so in its type. Eiffel leaves
  it to the programmer. C++ asks of a comparison given to an algorithm that it change nothing, and
  checks nothing; Rust lets an `eq` write through a `Cell` and gives no error.

## Decisions

### D1: a contract reaches no write of something shared

1. By signature: a contract passes no value that is not Freeze, no `Ptr` and no `MutView`. It is local,
   and it refuses reads: `pre p.addr() != 0` and `pre hits.load(o) > 0`.
2. By what runs, over the call graph (recommended). A function *may change something shared* when
   it, or a function it calls, runs a std operation that writes through a shared value, and a
   parameter of its own can hold one. With no such parameter, what it writes is its own. The may-wait
   bit (R1042) is computed the same way.

Option 2, as recommended. The std operations are one list (`Entry::shares` in `yan-std`), and a test
fails for a new one that is in neither that list nor the list of those that only read. `lock` counts,
since it can wait and gives a place to write. A pointer made from a number is shared with every
caller. The `Drop` of a value that a function makes runs there (5.4), so it counts too. A foreign
function needs its library's capability (R1600), and one marked `uses none` is its author's claim
(12.2).

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1602

### D2: the caller answers for a function value or a `dyn` value

1. A contract calls no function value that its function was given. It is the simplest rule, but the
   accepted rows let a contract call one (R1519, R1523, RFC 0214), and ten cases do.
2. A function type says that a call has no effect, as it says `waits` (R1042). It is a new word in
   every signature that wants it.
3. The parameter that a contract calls is asked to have no effect, and a caller is checked at the
   argument, as for a `par` parameter (R436, R1292) (recommended). The contract is part of the
   signature, so the caller can see what is asked. A caller that passes on its own parameter is
   asked in turn.

Option 3, as recommended. As for `par`, the check of a function value goes by what it holds: a
capability other than `alloc`, a shared value that it captures or is given, or a `var` that its body
writes. One that only reads an `Atomic` is refused too, and the message says so; the contract can read
the `Atomic` itself.

A `dyn` value is a value with its trait's functions for the type it was made from (R1004), and that
type has impls the program can see. So it is checked by what the functions that the contract calls do
for that type, not by what it holds. A function value or a `dyn` value that a function of the module
returns is taken to have an effect, since the caller cannot see what it holds.

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1603

### D3: the call that gives a type answers for the type's impls

A contract may call a trait's function on a type parameter, `pre x.look()` with `x: T`. Which body runs
depends on `T`.

1. At the contract, when any impl of the trait in the program has an effect, as E714 and E318 follow a
   dispatched call (decision #2747). It names code that is not at fault: a library that checks clean
   alone is refused in someone's program, because of an impl that may never reach it.
2. On the trait: a method says that it has no effect, and each impl is held to that, as an impl may not
   exceed its trait's `waits` (R1042). It names the impl, and a library checked alone says everything.
   But it is a new word in three surfaces. Without the word on a trait of another package, no contract
   could call its functions. And for a trait of std, `Eq` for one, it refuses an impl that no
   contract calls.
3. At the call that gives `T` a type whose impl has an effect (recommended). The two meet only there, and
   that call's author wrote it. Send is decided the same way (R1040, #2758), and so is a bound (E221). A
   caller that gives a type parameter of its own is asked in turn.

| | Names | `yan check` of a library alone | A new impl elsewhere |
| --- | --- | --- | --- |
| 1 | the contract | clean, and may fail in a program | can break the contract |
| 2 | the impl | complete | is refused itself |
| 3 | the call that joins them | clean, and stays clean | changes nothing until it is given |

Option 3, as recommended. It is D2 for a type in place of a value, so there is one rule: whoever gives a
contract something answers for it. The message names the contract's function and the impl's.

**Operators follow the same rule.** 10.3 says that surface operators resolve to trait functions, that
`==` is `Eq`'s, and that a user type may implement it, and gives an operator no meaning of its own beyond
that. It has generic code compare under its bounds (R1507), so `T` is where the impl comes in. So
`xs == ys` is allowed in every contract, and a call that gives it elements whose own `==` changes
something is refused. Where the contract itself names that type, the error is at the contract, which has
both. A std function calls the impls that its bounds name, so `xs.len()` of such a list is not refused.

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1604

## Spec changes

- 8.4: the last two sentences of the paragraph on R1600 and R1601, and a paragraph for these rows.
- 25: E621.
- RFC 0244: its open part.
