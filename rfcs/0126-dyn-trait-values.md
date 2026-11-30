# 0126: `dyn Trait` values: coercion, dispatch, receivers and supertraits

- Status: accepted
- Research: #1244, #1273 item 3, `docs/research/2026-11-14-ub-ptr-dyn-design.md` (D7, T14)
- Rows: filled in when the rows PR lands

## Summary

R1004 fixes the representation of a `dyn Trait` value (an owned pair of a boxed datum and a
vtable) and R1005 its object safety, but neither says how a program makes one, how a call through
one is written in Yan Core, what a `take self` method does through one, how associated types are
fixed, or how supertraits and upcasts work. R1005 also exempts methods "marked `where Self: Sized`",
which Yan cannot write: it has no where-clauses (15.3) and every Yan type is sized. Nothing of
`dyn` past the type syntax is implemented: elaboration rejects `dyn` types with E017, and neither
backend has a vtable. This RFC settles the open points so the code of #1273 item 3 has a spec to
implement, on all three surfaces, the interpreter and native.

## Decisions

### D1: explicit coercion, spelled `as dyn Trait`

A value becomes a `dyn Trait` only by an explicit coercion. In Yan and Yan Agent it is the cast
`e as dyn Trait[args]`. Yan already has the cast (`cast = postfix {"as" base}`, 15.2). Yan Agent
has no cast expression (13.2 uses `as` only in imports, `with` and patterns), so it gains one
narrow production, `postfix "as" "dyn" path ["[" ... "]"]`, with the precedence of Yan's cast;
`as` in an expression must be followed by `dyn` and a name, so `with e as NAME` and `pat as NAME`
keep their meaning. Yan Agent also gains `dyn` as a soft keyword in type position, with the type
`dyn Trait[args]` spelled as in Yan. In Yan Core it is a right-hand side of its own,
`"dyn" ("move" | "copy") Place`, legal only where the target type is known from the `let`, `var`
or assignment it appears in:

```
let d: dyn Area = dyn move p
```

`move` boxes the value and ends the source binding; `copy` boxes a copy of a `copy` value. The
source type must implement the trait with the given arguments (E221 otherwise, at the cast). A
concrete value where a `dyn Trait` is expected is E201, with an auto-fix that inserts
`as dyn Trait`.

Options weighed: implicit coercion at an expected type (Rust's unsizing, Go's interface
assignment, Swift's `any P`, SE-0335, which made the existential type explicit but kept the
conversion implicit), and an explicit form. Design law 5 ("nothing implicit at run time") and
R1004 ("a coercion ... is explicit") rule out the implicit forms, since the coercion allocates. The
cast reuses Yan's `as` production (15.2) and reads as a conversion. For Yan Agent, Python's own
spelling, `typing.cast(T, x)`, is a no-op at run time and would hide an allocation, so Yan Agent
takes Yan's spelling, limited to `dyn` targets, rather than a general cast. A Core keyword form keeps
Core free of a pseudo-intrinsic taking a trait, which `TArg` cannot express.

- Decision: accepted as recommended, 2026-11-30, under Antonio's standing instruction of
  2026-11-30 to accept the most correct long-term option.
- Row: (R number once accepted)

### D2: `dyn Trait` implements `Trait`

`dyn Trait[args]` implements `Trait[args]` and, through it, every trait `Trait` reaches by its
supertraits, by an impl built into the language whose methods call through the vtable. A method
call on a `dyn` value is therefore an ordinary trait call, `d.area()` in the surfaces and
`area(let d)` in Yan Core, and `dyn Area` satisfies a bound `T: Area`, so `total[dyn Area](let d)`
monomorphizes to one indirect call per method call. A written `impl Area for dyn Area` overlaps the
built-in impl (E220).

This is Rust's rule (`dyn Trait: Trait`) and needs no new call form in Yan Core; the alternative, a
dedicated `dyn` call form, would split every trait call site in two and keep `dyn` values out of
generic code.

- Decision: accepted as recommended, 2026-11-30, as D1.
- Row: (R number once accepted)

### D3: receivers

A `let self` or `inout self` method receives the data pointer and does not touch the box. A
`take self` method is callable through `dyn`: the vtable entry moves the value out of the box,
frees the box through `alloc`, and calls the method; the `dyn` value is consumed, as by any `take`.

Rust disallows by-value `self` through `dyn` because its trait objects are unsized and it lacks
unsized locals. A Yan `dyn` value owns its box, so the shim is a move and a free, and refusing
`take self` would make consuming traits (`IntoIter`, builders) impossible to use dynamically.

- Decision: accepted as recommended, 2026-11-30, as D1.
- Row: (R number once accepted)

### D4: methods left out of the vtable: `@no_dyn`

R1005's exemption "a method marked `where Self: Sized`" is replaced by the method attribute
`@no_dyn`. A `@no_dyn` method is exempt from the object-safety rules: it may be generic and may use
`Self` anywhere. It has no vtable entry, and a call of it on a `dyn` value, or through the
built-in impl of D2 in generic code instantiated at a `dyn` type, is a new E code at the call,
naming the method. `@no_dyn` joins the attributes a trait method may carry (10.2, RFC 0111); on anything else it is E295.

Rust's `where Self: Sized` works because a Rust trait object is unsized; in Yan the bound would be
true of every type and could not mark anything. An attribute says what it means and fits the
attribute list a method already has.

- Decision: accepted as recommended, 2026-11-30, as D1.
- Row: (R number once accepted)

### D5: fixing associated types

The type arguments of `dyn` take named associated-type bindings after the positional arguments:
`dyn Iterator[Item = i64]` in all three surfaces and Yan Core (`TArg` gains `Name "=" Type`, only
inside a `dyn` type). R1005's "no associated type without a fixed value in the `dyn` type" then
means each associated type of the trait and its supertraits is bound exactly once; a missing one is
E333, a binding of a name the trait does not declare is E203, and a second binding of one name is
E333. Two `dyn` types are equal when their traits, arguments and bindings are equal, bindings
compared by name.

This is Rust's spelling (`dyn Iterator<Item = i32>`); without it R1005 makes every trait with an
associated type, `Iterator` first, unusable as `dyn`.

- Decision: accepted as recommended, 2026-11-30, as D1.
- Row: (R number once accepted)

### D6: vtable layout, supertraits and upcasts

A vtable is, in order: drop, size, align; the methods of each supertrait, depth first in the order
the supertraits are listed, each trait once at its first occurrence; the trait's own methods in
declaration order, `@no_dyn` ones left out; then one pointer per trait reached through
supertraits, in the same order, to the vtable of the same type for that trait. `e as dyn Super`
on a `dyn Sub` value (an upcast) replaces the vtable pointer by that entry and keeps the box. A
cast between `dyn` types of unrelated traits is E201.

Rust stabilized trait upcasting in 1.86 (RFC 3324) with vtables that carry their supertraits'
vtables; storing the pointers makes an upcast constant time with no lookup, and keeps the layout
a function of the trait alone, as R1004 requires.

- Decision: accepted as recommended, 2026-11-30, as D1.
- Row: (R number once accepted)

### D7: ownership, size and stage 0

A `dyn Trait` value is affine: never `copy`, moved like any owned value, and dropped once (vtable
drop, then the box freed through `alloc` with the vtable's size and align). A zero-sized datum
allocates nothing; its data pointer is a dangling pointer aligned to the vtable's align. The pair
is two pointers wide. A `dyn` value may be built and used at stage 0; one that would cross into run
time is E262. A `dyn` type in an `extern` signature is not FFI-safe, under the existing rule for
non-FFI-safe types.

- Decision: accepted as recommended, 2026-11-30, as D1.
- Row: (R number once accepted)

### D8: interpreter and native agree

The interpreter keeps the datum with its runtime type and dispatches by that type; native code
dispatches through the vtable. Both run the same drop at the same point, so a program's output and
its drop order are the same on every backend; the differential run covers `dyn` cases.

- Decision: accepted as recommended, 2026-11-30, as D1.
- Row: (R number once accepted)

## Spec changes

- 3.5 (Yan Core grammar): `Rhs` gains `"dyn" ("move" | "copy") Place`; `TArg` gains
  `Name "=" Type` inside a `dyn` type; the rules list states where the `dyn` right-hand side is
  legal (D1, D5).
- 10.2: R1004 gains the coercion (D1), the built-in impl (D2), receivers (D3), the vtable layout
  and upcasts (D6), and ownership, zero-sized data and stage 0 (D7); R1005 replaces `where
  Self: Sized` by `@no_dyn` and states associated-type bindings (D4, D5); the method-attribute list
  gains `@no_dyn`.
- 13.2 (Yan Agent grammar): `dyn` soft keyword; `base` gains `"dyn" path ["[" ... "]"]` with
  bindings, and a cast production `postfix "as" "dyn" path ["[" ... "]"]` (D1, D5).
- 15.2 (Yan grammar): `nbase`'s `dyn` form gains bindings (D5).
- 10.2: the interpreter and native agree on `dyn` dispatch and drop (D8).
- 25: the new E code of D4; E201, E221, E333 and E262 gain the uses above.
- Appendix A: rows for D1 to D8; R1004 and R1005 rows updated.

Cases, one per row, land with the rows: a run case per surface (coercion, call, generic call at a
`dyn` type, `take self`, supertrait call, upcast, drop order), and fail cases for E201 with its fix,
E221, E333 (missing and doubled bindings, generic method, `Self` parameter), the D4 code and E262.
