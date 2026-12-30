# 0239: `Owned` C pointers

- Status: accepted
- Research: none; the options are below
- Rows: R1584

## Summary

12.5 says an `Owned[T, free_fn]` is allocated by C and dropped by calling `free_fn` once. The type was accepted in a signature and nothing else worked: no backend could hold one, and no operation reached the pointer in it. This RFC says what its drop is, how a program uses the pointer, and how it gives it back (#1524 item 2).

## Decisions

### D1: the drop

Dropping an `Owned[T, f]` calls `f` with the pointer, wherever the value is dropped: at the end of its scope, over an assignment, or inside a record, a list or an `Option` (R343, R1583). `f` is an extern function of the module that takes one `Ptr[T]`, or a `Ptr[c_char]` when `T` is `CStr`; its result is ignored. Any other name is E200 and any other parameter E201, at the result type. A copy is E428, as of any value whose type has its own drop.

The call passes no capability, although the function belongs to a library that has one: releasing what a handler made is that handler's work and no operation of the program (5.4). Asking for the capability at the drop would put it in the signature of every function that merely holds the value.

- Decision: as above (standing acceptance, #2437, 2026-12-30)
- Row: R1584

### D2: reaching the pointer

Two methods, in `std.ptr` as `raw` and `into_raw`:

- `p.raw()` is the pointer, still owned by `p`. It is safe to take, as `as_ptr` of a list is; using it is `unsafe`, and it dangles once `p` drops.
- `p.into_raw()` takes `p` and gives up the drop. The caller frees the pointer, or passes it to a C function that does.

The names are Rust's (`Box::into_raw`, `CString::into_raw`), which has the same split. Alternatives: `as_ptr` for the first would share a name with the list method, whose Yan Core spelling already names a list; an implicit conversion to `Ptr[T]` would let `free(p)` free a pointer that `p` frees again.

- Decision: as above (standing acceptance, #2437, 2026-12-30)
- Row: R1584

### D3: parameters

An extern parameter of type `Owned` stays E017. A C function that takes ownership declares `Ptr[T]` and is called with `p.into_raw()`, which says at the call that the ownership goes. A `take` parameter on an extern item, which 12.5 names, needs a convention in Yan Core's extern items, and changes no program that `into_raw` cannot write.

- Decision: as above (standing acceptance, #2437, 2026-12-30)

## Spec changes

12.5: a paragraph on `Owned`.
