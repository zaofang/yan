# 0167: Calls through a bound

- Status: accepted
- Research: none (the evidence is in D1 and D2)
- Rows: R1342, R1343

## Summary

`x.same(y)` on a value whose type is a type parameter bounded by a trait with a method `same` called a function `same` of the module instead, whenever the module had one: E201 or E202 in the elaborator, and a call of the wrong function in Yan Core (#2679). 17.2 orders the steps of method resolution by the module that declares the receiver's type, but a type parameter and a `dyn` type are declared by no module, so the order said nothing about them. And Yan Core wrote a call through a bound as a bare `same(let x, let y)`, the spelling of a call of the module's function `same`, so even a correct elaboration was run as the other call. This RFC places a bound's methods in the first step and gives the call a Yan Core spelling of its own.

## Decisions

### D1: a bound's methods are the receiver type's step

For a receiver whose type is a type parameter, the first step of 17.2 is the functions of the traits its bounds name and of their supertraits; for `dyn Trait`, those of the trait and its supertraits; for a concrete type, the methods its impls give it as well as the functions of its module. A function of the current module with the same name is then at a later step: W819 flags it, and it is reached only as `same(x, y)`.

Options:
- A (chosen): the bound's methods are the first step.
- B: the current module's function first, as the elaborator did. A program that adds a helper `same` changes what every bounded `x.same(y)` in the module calls, which 17.2 rules out for a dependency ("a dependency that adds a function never changes or breaks a call").
- C: E250 when a module function shares a name with a method a bound gives a receiver. Rejects programs 17.2 accepts for concrete types (`d.get(k)` beside a module's `get`).

Evidence:
- 17.2 already says it of a concrete receiver: "A function of the current module named like a method of the receiver's type is therefore reached only as `f(x)`, never as `x.f()`". R1212 and R1246 say a value of a bounded parameter "calls the functions of" the trait; A reads the step order the same way for the parameter.
- Rust resolves `x.same(y)` on `T: Same` among the methods of `T`'s bounds only; a free `fn same` is never a method candidate, and is called as `same(x, y)` (Reference, "Method call expressions"). Swift resolves a member on a value of a generic type through its protocol constraints, never through a global function of the same name. Haskell has no method syntax, and a top-level `same` beside an imported class method `same` is an ambiguous occurrence at the use: no language of the three lets the module's function win silently.
- A keeps 16.5's stability argument: a name added at a later step never changes an earlier step's call.

- Decision: A (agent under standing acceptance #2437, 2026-12-03, #2707)
- Row: R1342

### D2: Yan Core names the trait

In Yan Core a call of a trait's function through a bound on a type parameter, or on a `dyn` value, is written with the path of the trait that declares the function, `Same.same(let x, let y)`, as a call on a concrete type is written with the type's, `P.same(let p, let q)`. It dispatches on the type of its first argument. A bare `same(let x, let y)` names the module's function `same` when there is one; with none it still dispatches on its first argument, as hand-written Yan Core may spell a call through a bound. The surfaces print the call as `x.same(y)`.

Options:
- A (chosen): the trait's path.
- B: the bare name, with each pass preferring the bound when the first argument's declared type is a bounded parameter. Yan Agent's `same(x, y)` and `x.same(y)` then elaborate to one Yan Core call when the module's `same` is generic, so the call written as a function is run as the method.
- C: the type parameter's name, `T.same(let x, let y)`. A path segment would then change with substitution, which no other path does, and `dyn` has no parameter to name.

Evidence:
- Every other Yan Core call already names its callee by path: `P.same` for a concrete receiver (R1028), `Share.share` for `share` (section 3). A takes the same form for the one call that had none.
- Rust's MIR names a call through a bound `<T as Same>::same`, a path through the trait that monomorphization resolves to the impl; Swift's SIL calls `witness_method #Same.same`, the protocol's requirement; GHC Core calls the class's method selector, an identifier of its own that no top-level binding can take. Each intermediate language keeps the trait in the call.
- One tree, one printing (16.5): elaboration emits A for every call through a bound, and raise prints A as the method form, which elaborates back to A.

- Decision: A (agent under standing acceptance #2437, 2026-12-03, #2707)
- Row: R1343

## Spec changes

- 17.2: the first step for a type parameter, a `dyn` type and a concrete type's impls (R1342).
- 10.2, method resolution: points to 17.2 for receivers of a type parameter or `dyn` type (R1342).
- 3, rules on the grammar: the Yan Core spelling of a call through a bound (R1343).
