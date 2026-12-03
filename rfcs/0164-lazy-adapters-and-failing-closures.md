# 0164: Lazy adapters and failing closures

- Status: accepted
- Research: this RFC (prior art below); the reproducer of #2663 and the probes in this RFC's PR,
  main 0d7756c, 2026-12-03; decision record #2671
- Rows: R1335

## Summary

A fail-transparent closure (4.6) passed to a lazy std.iter adapter (`map`, `filter`, `take_while`,
`flat_map`, `itertools.accumulate`, ...) does not run at the adapter: the adapter stores it in the
iterator it returns, and it runs, and fails, when a later call pulls that iterator (`collect`,
`next`, `sum`, a `for` loop, R515). R1173 made the adapter call the fallible one, so a handler
written on the adapter type-checked and never ran, while the pulling call, which does fail, was
treated as infallible: a program checked clean and then failed out of a function without `fail`
(#2663). This RFC says which call is the higher-order call of R1173 when a closure is stored in an
iterator: the call that pulls the iterator, not the one that builds it.

## Prior art

- **Rust.** `?` in a closure returns from the closure, so a failing step makes `Result` items.
  `Iterator::map` is lazy; the failure is observed where the iterator is consumed:
  `collect::<Result<Vec<_>, _>>()` (the `FromIterator` impl for `Result` stops at the first `Err`),
  `try_fold`, `try_for_each`, or the `?` on each item of a `for` loop. The adapter call cannot fail.
- **Swift.** The eager `Sequence.map` is `rethrows`: it throws exactly when its closure throws.
  `LazySequenceProtocol.map` takes a non-throwing `@escaping` closure, so a throwing closure is
  refused at the lazy adapter. For async sequences, SE-0421 gives `AsyncIteratorProtocol` a `Failure`
  type and `next()` `throws(Failure)`; `AsyncThrowingMapSequence` carries the closure's throwing in
  the sequence's type and the pull (`try await it.next()`, `for try await`) is the throwing call.
- **Java.** `Stream.map` takes a `Function`, which declares no checked exception, so a lambda that
  throws one is refused; wrapping it in an unchecked exception is the common workaround, and the
  failure then surfaces at the terminal operation untyped.
- **Koka and effect systems.** A function value's type carries its effect row (`(int) -> exn int`);
  a structure holding such a function carries the row in its type, and the effect is raised where
  the stored function is called, which for a lazy stream is the pull.
- **Python.** `map` and generator expressions are lazy; an exception raised by the function
  propagates from the `next()` that runs it (a `for` loop, `list(...)`), never from `map(...)`.

Every language that accepts a failing step in a lazy pipeline reports the failure at the pull, and
every typed one that tracks it makes the pull the fallible operation. The languages that refuse it
(Swift's sync lazy adapters, Java) do so because their closure types cannot carry the failure, and
Java's refusal is a known cost: the failure still happens, untyped.

## Decisions

### D1: a std call that returns an iterator runs no closure it takes

Every std function that returns an `iter` (the lazy adapters of R510, `itertools.accumulate` and the
other R936 functions) stores the closures and iterators it takes in the iterator it returns and runs
none of them before a pull (R515; the interpreter's pipeline stages, `crates/yan-interp/src/iter.rs`,
are all lazy). Such a call is not fallible with a failing closure it takes: `else`, `try` and a
`Result` binding on it are refused as on any call that cannot fail (E201), and a bare one passes no
failure up. The iterator it returns holds the closure, and an adapter that takes that iterator holds
it in turn; one that takes several holds the union of their failures, in the order of R1173.

Options weighed:

1. Refuse a failing closure passed to a lazy adapter, with a new diagnostic. Sound and small, but it
   rejects `xs.iter().map(lambda v: check(v)?).collect()` in a function with `fail`, which spec 4.6
   allows (an adapter chain that does not escape is second-class, R513, so its closures are
   non-escaping) and which the interpreter runs since #2651, and it is the restriction Swift and
   Java chose because their types could not carry the failure; Yan's per-local fact can.
2. Carry the failure in the iterator's type (`iter[T, E]`, as Swift's typed `Failure`). Sound, but it
   adds a type parameter to every std.iter signature and to the surface types of both surfaces, for
   a fact that never leaves the function: an iterator over a borrowed source is second-class (R513).
3. Recommended: carry it as the fact the passes already keep per local for a failing closure (4.6;
   `yan_core::failing`, the same fact R1173 uses for a closure carried in an `Option`). No new type,
   syntax or diagnostic, and the handled-at-the-call rule stays one rule.

- Decision: option 3, under the standing acceptance (#2437), 2026-12-03; record #2671
- Row: R1335

### D2: the call that pulls the iterator is the higher-order call

A call that takes an iterator holding a failing closure is the higher-order call of R1173 for that
closure: a consumer (`next`, `collect`, `fold`, `sum`, `count`, `any`, `all`, `find`, `min`, `max`),
a std function that takes an iterator directly (`set`, `dict`, `sorted`), and any user function the
iterator is passed to. It is fallible at that call: `else`, `try` and a `Result` binding on it see
the closure's failure (so `it.next() else v` handles the failure, as for any fallible call that
returns an optional), and a bare one passes it up, E310 in a function without `fail`. A `for` loop
pulls with a call no handler can be written on, so the failure passes up.

- Decision: as proposed, 2026-12-03; record #2671
- Row: R1335

### D3: a user function that returns an iterator

A user function's body is not known to be lazy, so a call of one that takes a failing closure and
returns an `iter` stays fallible at the call (R1173) and its iterator also holds the closure (D2),
whether or not the call was handled. Elaboration reports one E310 for the closure's one raise.

- Decision: as proposed, 2026-12-03; record #2671
- Row: R1335

## Not decided here

An iterator holding a failing closure that escapes (is returned, or stored) carries its closure out
of the function, which 4.6 does not allow a failing closure to do; the check is the same one a
returned failing closure needs and is filed as #2670. Native code refuses a failing closure passed
to a std intrinsic by name until #2649 (M1b).

## Spec changes

4.6, the fail-transparent closures paragraph: the rule of D1 to D3.
