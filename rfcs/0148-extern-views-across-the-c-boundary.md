# 0148: Extern views across the C boundary

- Status: accepted
- Research: [Study: extern views across the C boundary](https://claude.ai/artifact/E8zbFpb3pAzXaZfodWLd2g), #2191, #2150 item 2
- Rows: R1280, R1281, R1282; E922

## Summary

12.5 says a `View[T]` or `MutView[T]` parameter of an extern item lowers to "ptr and len", but not how that meets a C signature. C passes arrays as a pointer with a count of any integer type, in any position, shared by several arrays, or with no count at all (out-arrays and length-1 out-parameters). This RFC makes a view cross as its data pointer and lets the declaration bind a count parameter to one or more views, as clang's `__counted_by`, which 12.6 already maps to `View`. Out-parameters become length-1 `MutView` arguments, so programs that use them run on the interpreter without opening yan-machine's host table.

## Decisions

### D1: how a view parameter maps to C arguments

A view parameter of an extern item crosses as one C argument, the address of its first element. Its length crosses only through a parameter of the same item whose default is `len(v)` or `len(v, w, ...)` naming view parameters of that item; that parameter is a bound count. Its type is a C integer type. Call sites never write it: the call fills it with the views' common length. Unequal lengths, or a length the count's type cannot hold, panic before the call. A view with no bound count crosses as a bare pointer. Any other default on an extern parameter, a `len` of anything but a view parameter of the item, a non-integer bound count, a view bound by two counts, and a bound count written at a call site are one error.

```
unsafe extern "C" lib llvm link "LLVM-18"
  unsafe `LLVMFunctionType`(ret: Ptr[c_void], params: View[Ptr[c_void]], count: c_uint = len(params), vararg: i32) -> Ptr[c_void]
  unsafe `LLVMAddIncoming`(phi: Ptr[c_void], vals: View[Ptr[c_void]], blocks: View[Ptr[c_void]], count: c_uint = len(vals, blocks))
```

Options:

1. Pointer then length as `c_size`, two adjacent arguments. Cannot express an `unsigned` count, a shared count, a count before the pointer, or a view with no count.
2. Pointer only; the caller passes `len(xs)` to an ordinary count parameter. Every shape, nothing checked.
3. Pointer only with a bound count (recommended). Every shape, checked at the call, reuses the parameter-default grammar and matches `__counted_by`.

- Decision: accepted as recommended (Antonio, standing acceptance of recommended options, 2026-11-30; recorded in #2191)
- Row: R1280, R1281, E922

### D2: out-parameters

An out-parameter is declared `MutView[T]` with no bound count and passed as `&a` of a one-element array (R919). The callee's writes are visible in `a` after the call on every backend. yan-machine's host table stays closed (#1363), except in a `yan run` (RFC 0237). "Out parameters become return values" in 12.5 is what `yan ffi import` wrappers do, not the extern item itself.

Options:

1. Open yan-machine to declared `lib` capabilities so `Ptr.of(&local)` works under `yan run`. Reopens the closed table.
2. Length-1 `MutView` (recommended). Needs D1's unbound view, no new surface.

- Decision: accepted as recommended (Antonio, standing acceptance of recommended options, 2026-11-30; recorded in #2191)
- Row: R1282

### D3: before byte layout

RFC 0083 D10 and #1524 item 2 put views crossing at L4, after L2 byte layout; today a native `View[Ptr[T]]` element is two words. Until L4 the runtime copies the elements into a C array before the call and, for a `MutView`, back after it, in one function shared by native code and the interpreter. The copy is not observable and is deleted at L4.

Amendment (2026-12-30, #1524): native code passes the address of the list's own elements, which lie in memory as C lays them out (#1522), and the copy is gone there. It was observable after all: a pointer C returned into a view, such as the result of `memchr`, pointed into the freed copy. The interpreter keeps values and still copies; a program that looks through such a pointer runs on the machine instead (RFC 0237).

- Decision: accepted as recommended (Antonio, standing acceptance of recommended options, 2026-11-30; recorded in #2191)
- Row: R1280 (the copy is not observable, so it has no row of its own; #1524 item 2 removes it)

## Spec changes

12.1 (bound counts, their panics and their error), 12.5 (the view row of the table and out-parameters), the grammars of 3 and 15.2, the diagnostic catalogue (E922), and cases: `extern_view_bound_count`, `extern_view_unequal_lengths`, `extern_out_parameter`, `e922_bound_count`.
