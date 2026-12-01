# Writing unsafe Yan

This guide is for code in an `ffi` module that uses `unsafe`: raw pointers, extern calls and `unsafe impl`.
It teaches spec 6.6 to 6.8 by example. The spec is the authority; this page links it and never restates it.
Most Yan code never needs `unsafe`, and code outside a package's `ffi/` directory cannot use it (E901, spec 12).

## 1. What `unsafe` means

Safe Yan code cannot cause undefined behaviour. Spec 6.7 lists every kind of undefined behaviour there is,
and the list is closed: if a program does something not on it, the result is defined. Only three things
can cause one of those sixteen items: an `unsafe` block, foreign code, or a wrong `unsafe impl`.

An `unsafe` block does not turn checks off. It marks code where the compiler trusts you to keep the
obligations of the safety contract, spec 6.8. The contract has two halves:

- What unsafe code may assume: values are valid for their type, `inout` does not alias, views point at live
  data, Send and Sync hold, borrowed places do not move.
- What it may not assume: that drops run, that a value keeps its address across a move, that safe `Ord`,
  `Eq` and `Hash` impls are lawful, any schedule, any layout without `@layout`.

When you write a block, you are the one who makes sure the assumptions hold for the code after it.

## 2. A justified block

Every `unsafe` block and `unsafe impl` carries a comment that starts `-- safety:`, in the comment lines
directly above it or at the end of its own line. The comment names the obligations the block meets and why
they hold. Without it `yan check` reports W865 (RFC 0140). The toolchain does not judge the argument; it
only makes sure one was written, so a reviewer reads the claim and the reason together.

This program sums a list through a raw pointer:

```yn include=examples/unsafe_sum/ffi/sum.yn
-- Sum a list through a raw pointer. The `unsafe fn` states its obligations as `pre` lines;
-- each `unsafe` block says in a `-- safety:` comment which obligations of 6.8 it meets.

unsafe sum_raw(p: Ptr[int], n: int) -> int =
  pre n >= 0
  var total = 0
  var i = 0
  while i < n
    var x = 0
    -- safety: the caller's `p` points at `n` live ints (`pre` and the call site below), and
    -- i < n keeps the offset inside that allocation (6.7 items 2 and 3)
    unsafe
      x = p.offset(i).read()
    total = total + x
    i = i + 1
  total

main() uses io =
  let xs = [3, 4, 5]
  var s = 0
  -- safety: `xs` holds 3 ints and stays alive and unmoved for the whole call,
  -- so `sum_raw`'s pointer is live and its `pre` holds
  unsafe
    s = sum_raw(xs.as_ptr(), xs.len())
  print(s)
```

```text out
12
```

Two kinds of `unsafe` appear here, and they do different jobs:

- `unsafe sum_raw(...)` declares an `unsafe fn`. It does not meet obligations; it states them, as `pre`
  lines that callers must make true (spec 6.8). An `unsafe fn` needs no `-- safety:` comment.
- Each `unsafe` block meets obligations. The block in `sum_raw` relies on the caller's pointer and on
  `i < n` to stay inside the allocation (6.7 items 2 and 3). The block in `main` makes `sum_raw`'s `pre`
  true and keeps `xs` alive and in place for the call.

A good comment names the 6.7 items or 6.8 assumptions at stake and says what keeps each one true. "This is
fine" or "trust me" satisfies W865 and helps nobody.

## 3. Pointers and provenance

A `Ptr[T]` is never null; a pointer that may be null is `Option[Ptr[T]]`. Every pointer carries provenance:
the allocation it may reach (spec 6.6). An offset outside the allocation is undefined except one past the
end, and an address turned back into a pointer reaches nothing unless it kept its provenance
(`with_addr`, `map_addr`). Aliasing follows Tree Borrows: a pointer derived from a place shares its tag,
and retags happen only at function entry and when a view is made.

Write the comment in those terms: which allocation the pointer comes from, why the offset stays in it,
and why nothing else writes the place while you hold the pointer.

## 4. Checking your argument

`yan run --ub` runs the program in the checked interpreter (spec 6.9). It tracks every allocation, tag and
move, checks the `pre` of each `unsafe fn` call, and reports any 6.7 item by number with a `yan replay`
trace. Run the program in section 2 with `--ub` and it prints `12`. Change the call in `main` to
`sum_raw(xs.as_ptr(), 5)` and `--ub` stops with `ub(3)` at the first read outside the allocation.

Every unsafe block in std needs tests that pass under `--ub`. Do the same for yours: a block whose argument
is right passes, and a block whose argument is wrong usually fails on the first test that reaches it.

## 5. `unsafe impl` and extern blocks

`unsafe impl Send` and `unsafe impl Sync` assert a fact the compiler cannot check, so they need the same
`-- safety:` comment as a block: say which data the type owns and why sharing or sending it is sound. The Yan
surface does not build `unsafe impl` yet (`yan check` reports it as unsupported).

An `unsafe extern` block (spec 12) declares foreign functions. Writing the block is the unsafe act, and
`yan audit` lists it; it needs no comment. Each call to an `unsafe` extern item goes in an `unsafe` block
like any other, with a comment that covers what the C function requires.

## 6. What `yan audit` shows

`yan audit` lists the claims a reviewer takes on trust: every extern block, `safe` item, `uses none` claim,
`unsafe impl` and `unsafe fn` with its `pre` lines (spec 12, 18.1). Read it before merging a change that
touches an `ffi` module. Listing each `unsafe` block with its `-- safety:` text is tracked in #2342.
