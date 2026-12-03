# 0165: Supertraits in Yan Agent

- Status: accepted
- Research: none (the evidence is in D1)
- Rows: R1336

## Summary

RFC 0112 gave traits supertraits in Yan (`trait Ord: Eq + Show`) and Yan Core (`trait Ord is Eq + Show { ... }`), but 13.2 has no spelling for them. The Yan Agent parser gives every trait an empty list and its printer drops the list, so a `.yn` or `.yir` trait with supertraits viewed as `.yag` loses them silently, and a `.yag` program cannot declare one (#2140 item 4). This RFC chooses the Yan Agent spelling, so that the projection prints the list and reads it back as the same tree.

## Decisions

### D1: supertraits are the trait's class bases

The list follows the name and type parameters, in parentheses, one trait per entry, separated by commas, each written as a bound is (a path with optional type arguments):

```python
trait Ranked(Same, Shown):
    def rank(self: Self) -> int: ...

trait Named(Into[str]):
    def tag(self: Self) -> str: ...

trait Conv[A](Into[A]):
    def twice(self: Self) -> A: ...
```

A trait with no supertraits has no parentheses. Inside them there is at least one trait and no trailing comma, so each tree has one printing; `trait X():` and `trait X(Eq,):` are E100 as any other unexpected token is. The rules of 10.2 (E200, E296, E297, E221, E343, the module paths of R1241) apply unchanged, since both surfaces parse to the same HIR `Trait.supers`.

Options:
- A (chosen): Python's class bases, `trait Ranked(Same, Shown):`.
- B: Yan's spelling, `trait Ranked: Same + Shown:`. Two colons on one line, the first of which no Python construct has, and the second still opens the block.
- C: bases joined by `+`, `trait Ranked(Same + Shown):`. Parentheses from Python, separator from Yan; Python reads it as one expression.
- D: no Yan Agent spelling; `resugar` reports a trait with supertraits as outside the subset (as it does an extern block). Fails loud, but leaves `.yag` without a feature every other surface has.

Evidence:
- Yan Agent is Python-shaped (13.1): `trait` reads as Python's `class`, and its signatures are `def ... : ...`, as in a `typing.Protocol`. In Python a protocol's super-protocols are its class bases: PEP 544 writes `class SizedAndClosable(Sized, SupportsClose, Protocol):`, and the standard library's `collections.abc` declares `class Collection(Sized, Iterable, Container)`. A reader or a model trained on Python reads A as "Ranked extends Same and Shown" without being told.
- PEP 695 (Python 3.12) writes a generic class `class ClassName[T](Base[T]):`: type parameters in brackets after the name, then the bases in parentheses. 13.2 already writes type parameters as PEP 695 does (`def f[T: Eq](...)`, `class Box[T]:`), so A is the order Python itself uses for `trait Conv[A](Into[A]):`, and a base with arguments is written as PEP 695 writes `Base[T]`.
- The lenient reader already treats `class E(Exception):` as Python's base list (N20); `(...)` after a type name in a declaration header has no other meaning in 13.2, so A adds no ambiguity. `trait` is a soft keyword only before a name, which A keeps.
- One tree, one printing (16.5): the parenthesized form is printed only when the list is non-empty, and the strict reader refuses an empty or trailing-comma list, so `print(parse(print(t))) = print(t)`. The order is the written order, which `TraitInfo.supers` and E296's order follow (R1210, R1214).
- B and C mix Yan's `+` into a Python header; B also places a bound-like `:` where Python has none, which a constrained decoder and a Python-trained reader both misread as the block colon.

- Decision: option A, decided 2026-12-03 under the lead's standing acceptance (#2437); decision #2675. The `derived` block, which Yan Agent cannot spell either, is not part of this fix: #2676.
- Row: R1336

## Spec changes

13.2 (`traitdef`, new rule `supertrait`), 10.2 (the Yan Agent spelling beside Yan's and Yan Core's).
