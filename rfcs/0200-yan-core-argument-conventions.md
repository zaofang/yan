# 0200: A Yan Core argument's `inout` matches its parameter's

- Status: accepted
- Research: probes on main 2bff391b, 2026-12-17 (#3822); the Lean model's `Arg.convOk`
  (`formal/YanCore/Typing.lean`); the conventions the elaborator writes, read from
  `yan view --as yir` of `conformance/yag/run/bindings/evaluation_order.yag`; Swift, whose
  `inout` parameters take only an argument marked `&` (The Swift Programming Language,
  "In-Out Parameters")
- Rows: R1478 (D1), R1479 (D2)

## Summary

Yan Core writes the convention of every argument (3), and an `inout` argument is written back
when the call returns (4.1). `yan check` never compared an argument's convention with its
parameter's. A `let` argument to an `inout` parameter passed, so the callee wrote into a
binding the caller holds as immutable; an `inout` argument to a `let` parameter passed too, and
locked the caller's variable for nothing. The surfaces report both (E404 and E405, 15.3), and the
Lean model of Yan Core refuses both (`Arg.convOk` requires the argument's convention to equal
the parameter's), but Core text written by an agent, a fuzzer or by hand reached the backends.

## Evidence

| Core call on 2bff391b | `yan check` | Lean model (`yancore check`) |
|---|---|---|
| `bump(let a)`, `fn bump(inout x: i64)` | clean | ill-typed |
| `read(inout a)`, `fn read(let x: i64)` | clean | ill-typed |
| `std.list.append[i64](let xs, let 1)` (R477 declares `inout xs`) | clean | refused |

The elaborator never writes either mismatch: in the evaluation-order case every `inout`
argument meets an `inout` parameter, module function and std intrinsic alike. It does pass
`let` to a `sink` parameter for a trivially copyable value (`std.dict.insert(inout d, let k,
sink v)` with an `int` key), which is why D2 is deferred rather than decided here.

## Decisions

### D1: `inout` arguments match `inout` parameters

Options: (a) leave Core unchecked and trust its producer; (b) require each argument's whole
convention to equal its parameter's, as the Lean model does; (c) require `inout` to match in
both directions now, reporting E404 when the parameter is `inout` and the argument is not, and
E405 when the argument is `inout` and the parameter is not, for every callee (module function,
method, `Fn`-typed local and std intrinsic, whose `var` parameters Core passes `inout`).

(a) lets an immutable binding change under a call. (b) would refuse the elaborator's own `let`
arguments to `sink` parameters of copy types, so it needs D2 first. (c) closes the write
through an immutable binding, reuses the codes that report the same mistake on the surfaces,
and needs no new code.

- Decision: (c), under standing acceptance (lead, 2026-11-30, #2437), 2026-12-17.
- Row: R1478

### D2: `let` and `sink`

Whether a `let` argument may meet a `sink` parameter (the elaborator writes it for a trivially
copyable value) and a `sink` argument a `let` parameter, and with what code otherwise.

Options: (a) require each value argument's convention to equal its parameter's, as the Lean
model's `Arg.convOk` does; (b) allow a `let` argument to a `sink` parameter when the value's type
is copyable, the Core copy left implicit.

Measured on main 23750797 (#3826): every call that `yan check` saw across the conformance
suite, difftest, the benches and tally, 64,496 calls. 330 paired `let` with `sink`, and each was
fixable where it was written. 286 passed `sink` to a `let` parameter of a std actor, `Lazy` or
`cluster.commit` function whose value the function keeps, so those parameters are now declared
`take`. 44 passed `let` to a `sink` parameter: dict keys the elaborator wrote for a subscript
store, `setdefault` and a dict comprehension, and hand-written `list.append(.., let v)` in two
bench programs and one conformance case. Elaboration now sinks the key, copying a local one that
is not copyable; raise removes that copy as elaboration's (R565), and a written `m.insert(k, v)`
carries the `Method` mark, so a store and an insert still print as written.

(b) needs a notion of copyability the Lean `Ty` lacks, and gives one call two Core forms, with
and without the copy written. (a) needs no proof change, matches explicit IRs that treat a
borrow passed for a by-value parameter as a type error (Rust MIR), and costs only the edits
above.

- Decision: (a), under standing acceptance (lead, 2026-11-30, #2437), 2026-12-18 (#3836).
  Mismatches are E427.
- Row: R1479

## Spec changes

- 4.1: a paragraph on argument conventions in Yan Core (R1478), and one on `let` and `sink`
  arguments (R1479).
