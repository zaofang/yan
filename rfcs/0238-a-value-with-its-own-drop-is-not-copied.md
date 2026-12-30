# 0238: A value with its own `Drop` is not copied

- Status: accepted
- Research: none; the options are below
- Rows: R1583

## Summary

R343 says a type's `drop` body runs once, when the value's owner drops it. No backend ran it (#4681). Running it makes two questions visible: what a copy of such a value means, and what order a type's own `drop` and the drops of its fields take.

## Decisions

### D1: copies

`copy x` is a deep copy (4.2), and the elaborator inserts one where a borrowed value is returned or stored. A field-by-field copy of a value that owns a C pointer or a descriptor owns the same one, so both drops would release it: a double free from code with no `unsafe` in it. Options:

1. **A copy is E428**, as a copy of a `@linear` value is, wherever the value is held: in a field, a payload, a tuple, a container, or behind a type parameter whose body copies.
2. **A copy is allowed and each one drops.** Right only when the type's author writes the copy, and Yan has no user-written `copy`.
3. **Only an implicit copy is refused.** `x.copy()` stays as unsound as before.

Swift allows a `deinit` only on a struct that is noncopyable. Rust refuses `Copy` on a type with `Drop` (E0184) and copies nothing implicitly; its `Clone` is written or derived by the author's choice. C++'s rule of three exists because the language chose option 2.

- Decision: option 1 (standing acceptance, #2437, 2026-12-30). A user-written copy can lift it later without breaking a program.
- Row: R1583

### D2: order

The type's own `drop` runs first, on the whole value, and then the fields it leaves are dropped in declaration order, as in Rust, C++ and Swift. The body can still read every field, which the other order would forbid.

- Decision: as above (standing acceptance, #2437, 2026-12-30)
- Row: R1583

## Spec changes

4.2: the copy. 5.4: the order. 25: E428.
