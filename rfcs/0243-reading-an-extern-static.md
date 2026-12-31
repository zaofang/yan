# 0243: Reading an extern static

- Status: accepted
- Research: #4604; Rust RFC 3484 (`unsafe extern` blocks with `safe static` items); POSIX.1-2024, `getopt` and `environ`; spec 12.1 and 12.2
- Rows: R1597

## Summary

Spec 12.1 declares extern statics "the same way" as extern functions and says nothing of reading one. Yan Core accepted a read without E903 and without the library's capability, the surfaces refused it, and no backend ran it. This RFC makes a read a call of the item without arguments, so what 12.1 and 12.2 say of a call holds for a read too.

## Decisions

### D1: a read is a call without arguments

1. In Yan and Yan Agent the static's name reads it. In Yan Core the read is `name(cap lib)`, a call without value arguments (recommended). C may change the static between two reads, so a read is an operation with a place in the order of effects, not a value. Every pass already treats a call that way, and a top-level `lazy` item is read by a call too (R1325).
2. The name is an atom in Yan Core. Then each pass that moves, repeats or drops atoms has to know that this one is not a value, which is a second representation of the same fact (practice 12).

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row: R1597

### D2: a read needs what a call needs

A read of a static of `lib c` needs `uses c`, and an `unsafe` static needs an `unsafe` block (E903). Without the capability a function could learn from a C library what its signature does not say, and a recorded run could not be replayed.

A static marked `uses none`, for a C constant, is left out: no program needs it, and a function marked `uses none` can return one.

- Decision: as written (2026-12-31, under standing acceptance, #2437)
- Row: R1597

### D3: what `safe` claims

A `safe` static claims that a read is defined at any time: the static has the declared type, holds a valid value of it, and no other thread writes it without the synchronization that C asks for. The read is one plain load. `errno`, which C allows to be a macro, is reached by `@errno` (R1306) and not by a static.

- Decision: as written (2026-12-31, under standing acceptance, #2437)
- Row: R1597

### D4: types, writes and addresses

The type is a C scalar, a `Ptr`, an `Option[Ptr[T]]`, which is `None` for NULL (R1581), or a `@layout(c)` record. A `CStr`, a view and an `Owned` are E904: nothing says how long what they borrow lasts, or who frees it. `Ptr[c_char]` holds a C string's address. No backend reads a record yet (E017).

A static stays no assignment target (E403, #4619), and its address is not offered. A C library sets its own variables through its functions; a program that must write one gives a C shim. Both can be added later without changing a program that reads.

- Decision: as written (2026-12-31, under standing acceptance, #2437)
- Row: R1597

## Spec changes

12.1 gains the paragraph on extern statics.
