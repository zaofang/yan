# 0189: An iter bound to a name and used as a list is collected

- Status: accepted
- Research: "Why AI first drafts of yan fail, and what closes the gap" (Claude Doc, 2026-12-11), on the R567 first drafts of 2026-12-09 (main 9a2b141, `bench/r567/results/s1-live-2026-12-09`, #3182), replayed at main 3441bcb; #3201
- Rows: R1463, R1466

## Summary

Models write `cs = s.chars()` and then use `cs` as Python's `list(s)`: `cs.sort()`, `cs.reverse()`,
`"".join(cs)`. In Yan Agent `chars()` returns a single-pass `iter[char]`, so each of these drafts is
rejected, and the checker's own note already says to `.collect()` it first. Four first drafts of the
2026-12-09 R567 run (MBPP 877 for two models, MBPP 456 for two) failed this way while the same
models' Python drafts passed. With `.collect()` added at the binding, each one compiles and passes
on main 3441bcb. The lenient reader already inserts `.collect()` where a bound iter is indexed,
sliced or measured with `len` (spec 14, R831, R936). This RFC extends that rule to list methods
called on the name. Yan, and `--strict`, keep the error.

## Prior art

- **Python.** `list(s)` is the idiom; strings are sequences, so `sorted(s)` and `s[::-1]` also work.
  Models carry that shape over to the method yan offers.
- **Rust.** `s.chars()` is a lazy iterator with no `sort`; the compiler's note points to
  `collect::<Vec<_>>()`. Yan matches this and keeps it in strict mode.
- **Swift, Kotlin.** A string is a collection (`sorted()`, `reversed()` work) or converts with
  `toCharArray()`; neither makes the view itself mutable.
- **Yan Agent precedent.** The lenient reader already turns Python habits into canonical yan when
  the meaning is unambiguous: an indexed bound iter is collected, an `int` meeting a `float` is
  converted, a directly iterated `str` is `s.chars()`.

## Decisions

### D1: collect a bound iter that is used with a list method

A name bound without annotation to an `iter` call result, and in the same body called with a method
that `list` has and `iter` lacks (`sort`, `reverse`, `append`, `extend`, `insert`, `pop`, `remove`,
`clear`, `get`), reads as bound to that result with `.collect()` added. The canonical form shows the
`.collect()`. A parameter, an annotated binding and a name bound to another name keep the error, as
for the existing collect rule.

The rule covers only iterators known to be finite: a source over a collection or a `str`
(`xs.iter()`, `s.chars()`, `s.bytes()`, `split` and the like), `iter.once`, `iter.empty` and
`iter.repeat(x, n)` with `n`, through any adapter of section 17. `iter.count(...)`, `iter.repeat(x)`
without `n`, and a `chain` or `zip` that reaches one of them keep E203, because collecting them at
the binding would exhaust memory even when the list method sits in a branch that never runs. The
same limit should apply to N37's existing bound-name case, which has the same exposure; the
conformance cases include one unbounded source for each.

Options weighed:

1. **Make `chars()` return `list[char]`.** Fixes these drafts but makes every `chars()` allocate,
   loses the single-pass view yan shares with Rust, and changes Yan as well as Yan Agent.
2. **Give `iter` the list methods.** `sort` and `get` on a single-pass value would have to collect
   silently on every call, which hides cost in Yan too.
3. **Extend the lenient reader's collect rule (recommended).** Yan Agent only, shown in the
   canonical form, the same shape as the rule that already exists, and measured: four drafts
   recovered, none broken, by replay.

- Decision: accepted, 2026-12-14, under the lead's standing acceptance (#2437); #3643. The
  finiteness limit is written as a deny-list: nothing is collected in a statement that reaches
  `iter.count`, or `iter.repeat` whose `n` is not a non-negative integer literal, anywhere in its expressions or
  through a name a binding of which reaches one (review of #3646). An allow-list of known
  finite sources would also refuse the iter results of user functions, which N37 collects today;
  the user function that returns an unbounded iterator is left as a gap (#3645).
- Row: R1463

### D2: an `else` fallback of `""` on a `char`

MBPP 639 (qwen) wrote `name.chars().get(0) else ""` and compared the result with `""`. D1 does not
reach it: the iterator is not bound to a name, so the checker stops at E203 (`get` on an `iter`)
and never types the fallback. Under N37's direct-call case or a `.collect()` written in, it would
fail next on the fallback, a `str` where a `char` is expected. Recommendation: no change for the
fallback. An empty string has no `char` reading, and the draft has a real type error. Recorded so
the case is not reopened.

- Decision: accepted as written (no change), 2026-12-14; #3643
- Row: none

### D3: the scope of a shadowing name

Review of #3646 (#3655) found four places where D1 read a name in the wrong scope: a lambda
parameter of the same name as an outer unbounded name made a finite iterator look unbounded; the
pattern names of every case hid the outer name in all cases; a case guard was read without its
case's names; and a lending call's result, which lowering moves through a temporary, was taken for
a name-to-name binding. Recommendation: follow the scopes lowering uses. A case's names hold for its
own guard and body, a lambda or comprehension parameter hides the outer name in the reach to an
unbounded source as it does in the list use, and whether a binding is name-to-name is read from the
source expression, so a call result is collected whatever temporary carries it.

- Decision: accepted, 2026-12-14, under the lead's standing acceptance (#2437); #3655
- Row: R1466

## Spec changes

Section 14 (lenient reader table and the strings paragraph) for D1. Conformance: one Yan Agent case
per method family (`sort`, `reverse`, `get`) and one `--strict` case that keeps the error.
