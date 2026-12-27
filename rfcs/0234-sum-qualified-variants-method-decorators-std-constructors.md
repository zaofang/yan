# 0234: Sum-qualified variants, method decorators and std constructors print back

- Status: accepted
- Research: none; the law 1 run (`tools/conform.py --laws`, interp) and `yan view --as yag --strict` on each
  case, main 1c1c428d, 2026-12-27 UTC
- Rows: filled in when accepted

## Summary

Three of the six law 1 cases of #2808 still fail on main 1c1c428d after #2828: `concurrency/once_in_method_body`
prints `Once[int]()` as `sync.once.Once()`, `proof/prove_fn_proven` drops `@prove` on a function and on an
impl method, and `types/sum_trait_method_call` prints `S.A()` and `S.B(n=7)` as `A()` and `B(n=7)`. Each is a
spelling Yan Core does not keep. D1 and D2 add a mark each (R838); D3 needs none, since the spelling it prints
is the only one that reaches the constructor. Raise checks each mark before use (R840).

## Decisions

### D1: a `SumQualified` mark for a variant written qualified by its sum

`Shape.Circle(r)`, of a variant no other sum of the module declares, lowers to `Circle { r }`: Yan Core names a
variant by its sum only where two sums share the name (R852 covers a std variant qualified by its module, not
by its sum). Raise prints the bare `Circle(r)`. Add `SumQualified` on the node the value became: the `let` or
assignment whose right side is the constructor or the nullary variant's name, joined by the right side's span,
or the argument or constructor field that takes the nullary variant's name; and on a `match` pattern written
`Sum.V`, at any depth (R1365). Raise prints the variant as `Sum.V` while the node is a variant that exactly one
sum of the module declares, or is already qualified by a sum that declares it, and refuses the mark otherwise.

Options: (a) the mark; (b) print every variant qualified (rejected: the canonical spelling is bare, and every
case that writes a bare variant would fail law 1); (c) keep the written path in Yan Core (rejected: Yan Core
names are canonical and enter item hashes, and a spelling is hash-neutral, 16.5). Recommend (a).

Evidence: on this branch the four cases of #2810 (`match/qualified_variant`, `match/qualified_variant_pattern`,
`std/qualified_std_variant`, `concurrency/atomic_ops` with D3) and `types/sum_trait_method_call`,
`ownership/borrowed_param_copy_prints_as_written` and `wire/item_names_shared_variant` print back byte for byte
under `--strict`.

- Decision: accepted under the lead's standing acceptance (#2437), 2026-12-27
- Row: (filled in when numbered)

### D2: `@prove` and method decorators print back

`@prove` on a function (RFC 0151) is read by elaboration and kept nowhere, and Yan Core keeps no attribute on a
method at all (R1354), so `@prove`, `@inline`, `@deprecated`, `@constant_time`, `@deny`, `@expect` and
`@forbid` written on a method of a trait or impl are dropped. `@prove` on a function joins the decorators the
`Decorator` mark records (R1371), valid on a function with no arguments. A new `MethodDecorator(m, k, name,
args)` mark on the trait or impl records each decorator written on method `m`, with its position `k` among the
method's written decorators and its string or bare-name arguments. Raise prints it on `m` while `m` prints in
the item, the decorator is one a method may carry (10.2, RFC 0111, RFC 0125) with the arguments elaboration
reads (`@prove`, `@inline` and `@constant_time` with none, `@deny`, `@expect` and `@forbid` with one or more
codes), and drops it otherwise.

Options: (a) the marks; (b) Yan Core keeps method attributes (rejected: a new Yan Core form and a hash change for
a spelling elaboration has already acted on); (c) a `Decorator` mark at the method's own node (rejected: the
walker has no node for a method, only for its parameters, contracts and statements, R837). Recommend (a).

Evidence: `proof/prove_fn_proven` prints back byte for byte under `--strict` on this branch.

- Decision: accepted under the lead's standing acceptance (#2437), 2026-12-27
- Row: (filled in when numbered)

### D3: std class constructors print with their type argument

`Once[int]()`, `Lazy[int](f)`, `Mutex[int](0)` and `Atomic[int](5)` lower to calls of `std.sync.once.Once[i64]`
and the like, which keep the type argument, and raise prints the module path without it (`sync.once.Once()`),
which does not load. The written form is the only one that reaches the constructor: on main 1c1c428d,
`Once()` and `Mutex(1)` are E200 (no function of that name) and `sync.once.Once[int]()` is E200 (no `sync`).
So no mark is needed: raise prints such a call as `C[T](..)`, with `T` in Yan Agent's names, wherever Yan Agent
can write `T` in an index (a name or a name with arguments), and as before otherwise.

Evidence: `concurrency/once_in_method_body`, `once_method_beside_own_fn`, `mutex_relock_deadlock`,
`ownership/once_callable_to_std_once_params` and, with D1, `concurrency/atomic_ops` print back byte for byte.

- Decision: accepted under the lead's standing acceptance (#2437), 2026-12-27
- Row: (filled in when numbered)

## Impact

Law 1 (`tools/conform.py --laws`, interp, release, 2026-12-27 UTC): main 1c1c428d passes 296, fails 69 and
skips 628; this branch passes 308, fails 57 and skips 628. Twelve cases move from fail to pass and none moves
the other way; laws 3 and 4 and N7 are unchanged.

## Spec changes

16.5: the marks table gains `SumQualified` and `MethodDecorator` and the `Decorator` row names `@prove`; the
validity paragraph (R840) states each check; a paragraph states how std class constructors raise.
