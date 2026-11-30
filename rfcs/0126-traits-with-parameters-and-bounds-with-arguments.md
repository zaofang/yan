# 0126: Traits with type parameters and bounds with type arguments

- Status: accepted
- Research: none
- Rows: R1245 (D1), R1246 (D2), R1247 (D3), R1248 (D4)

## Summary

The grammar has always let a trait declare type parameters (`trait Into[A]`) and a bound give a trait arguments (`T: Into[str]`), and RFC 0123 D2 builds supertraits with arguments on both. Section 10.2 says what neither means, and the toolchain refuses both. This RFC settles the meaning of a trait with parameters, of a bound at arguments, of a parameter that only a bound names, and the Yan Core spelling (#2257 items 1 and 4). Supertraits with arguments stay RFC 0123 D2.

## Decisions

### D1: a trait declares type parameters, and an impl gives one argument for each

Options:
- A (recommended): the parameters of `trait Into[A]` are in scope in every signature and default body of the trait. An impl names the trait at one type argument per parameter, `impl Into[str] for P`, and its definitions have the trait's signatures after substituting the arguments for the parameters, as `Self` and the associated types are substituted (E298 otherwise). A trait named with a number of arguments other than the number of its parameters, in an impl or in a bound, is a new error.
- B: traits take no parameters; associated types only.

`From[E]` and `Index[K]` are std traits of this shape already, and an associated type cannot say that one type converts into several others.

- Decision: option A, accepted under the lead's standing acceptance of 2026-11-30 (cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1245; code E343

### D2: a bound at type arguments

Options:
- A (recommended): `T: Into[str]` holds of a type that has an impl of `Into` at arguments equal to the bound's, and of a type parameter that carries the same bound; any other type argument is E221, naming the trait at its arguments. The arguments may name the other type parameters of the function or impl (`f[A, T: Into[A]]`), and are compared after the call's type arguments are substituted. Inside, a value of type `T` calls the trait's functions with the bound's arguments in place of the trait's parameters.
- B: a bound's arguments are matched up to subtyping or conversion.

A is equality of types, the rule coherence already uses (R1229).

- Decision: option A, accepted under the lead's standing acceptance of 2026-11-30
- Row: R1246

### D3: a type parameter that only a bound's arguments name

Options:
- A (recommended): in `via[A, T: Into[A]](x: T) -> A`, once `T` is known from the call's arguments, `A` is the argument at which the type given for `T` implements `Into`, when exactly one impl (or, for a type parameter, one bound) of that trait says so. With none or several it is not inferred from the bound.
- B: such a parameter is always written at the call.

A is what a reader expects of `x.into()`, and it never picks between impls.

- Decision: option A, accepted under the lead's standing acceptance of 2026-11-30
- Row: R1247

### D4: Yan Core spelling

Options:
- A (recommended): a bound in Yan Core is a trait at its arguments, `TParam ::= ["comptime"] Name ":" Kind ["is" Named {"+" Named}]`, as an impl's trait already is: `fn text[T: Type is Into[str]]`.
- B: Yan Core drops a bound's arguments.

B would make Yan Core lose what the surfaces say.

- Decision: option A, accepted under the lead's standing acceptance of 2026-11-30
- Row: R1248

## Not decided here

Each is refused by the toolchain with its own message and listed in the gap issue #2273: a second impl of one trait for one type at other arguments (legal by R1229; a method call must then choose an impl), bounds on a trait's own parameters, a `derived` block in a trait with parameters, a bound with arguments on a parameter of a record or sum, an impl with type parameters of a trait with arguments, and the std traits `From` and `Index` as bounds.

## Spec changes

10.2 (traits with parameters, bounds), 3.5 (`TParam`), 25 (E343).
