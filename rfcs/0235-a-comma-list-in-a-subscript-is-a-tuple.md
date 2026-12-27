# 0235: A comma list in a subscript is a tuple

- Status: accepted (2026-12-27, under standing acceptance #2437); issue #2830
- Research: no study (no Claude Doc). The evidence is below: runs on main a6f45d3e and on the
  fix (`yan run` on the interpreter and Cranelift, `yan view --as yag`, `yan fmt`), the 13.2
  grammar and the tools that read it, elaboration's readers of a type in an index, and Python's
  subscription grammar as CPython 3.13's `ast` module parses it.
- Rows: R1569 (D1), R1570 (D2), with their conformance cases in the same PR (case with row,
  #1025).

## Summary

The type `dict[str, int]` is written so in an annotation (13.2 `base`), but in the index of a
call target it failed E100 at the comma: `json.parse[dict[str, int]](s)` did not parse, because a
13.2 subscript holds one `expr` or a `slice`. Elaboration already reads `Index(dict, Tuple(str,
int))` as `dict[str, int]` (`written_ty`, `type_expr`), and 17.3 maps `dict[str, V]` to a JSON
object, so only the reader stood in the way, and raise had no Yan Agent spelling for a `Map` type
argument (#2805 gap). This RFC adopts Python's subscription rule: a comma list in a subscript is a
tuple written bare, which on a generic call target is its type-argument list (D1). `yan fmt` keeps
the form written, and raise prints a tuple index bare, so a codec call's `Map` type argument
prints back as `dict[K, V]` (D2).

## Evidence

- **What main does.** On main a6f45d3e, 2026-12-27:

  | Program | main | this RFC |
  | --- | --- | --- |
  | `d = json.parse[dict[str, int]]("{\"k\":1}") else err -> {}`, `io.print(f"{len(d)}")` | E100 `unexpected ,; expected ]` at the comma, on both backends | prints `1` on the interpreter and Cranelift |
  | the same with `dict[(str, int)]` | prints `1` on both backends; `yan view --as yag` refuses: "a codec call whose type argument has no Yan Agent spelling" | prints `1`; `yan view` writes `dict[str, int]` |
  | `d[1, 2]` on a `dict[tuple[int, int], int]` | E100 | `3`, as `d[(1, 2)]` |
  | `fs[i](5)` on a `list[Callable[[int], int]]` | `10` | `10` |

- **The grammar.** 13.2 has `postfix = atom {... | "[" (expr | slice) "]" | ...}` and `place =
  NAME {"." NAME | "[" expr "]"}`. An `expr` holds no top-level comma, so no expression spells a
  type of two arguments. `list[int]` works only because it is an expression, `list` indexed by
  `int`. The annotation rule `"dict[" type "," type "]"` applies only where a `type` is expected.
- **Elaboration already reads the tuple.** `written_ty` (codec calls, `std_calls.rs`) takes
  `Index(c, Tuple(ks))` as `c` applied to `ks`, giving `dict[K, V]`; `type_expr` (type arguments
  in argument position, RFC 0051 D1) does the same for any generic name and reads
  `Callable[[A], R]` as `Index(Callable, Tuple(List, R))`. The parenthesized `dict[(str, int)]`
  runs on main for this reason. A parser change alone gives elaboration the tree it already reads.
- **Python.** Python's PEG grammar has `slices: slice !',' | ','.(slice | starred_expression)+
  [',']`: a comma list in a subscript is a tuple. CPython 3.13's `ast` parses `d[1, 2]` and
  `d[(1, 2)]` to the same `Subscript(d, Tuple(1, 2))`, `dict[str, int]` to `Subscript(dict,
  Tuple(str, int))`, and `f[int, str](x)` to a call of that subscript. PEP 484 and PEP 585 spell
  every generic of two parameters this way, so this is the spelling Python programs and models
  write. 14.1 (R216) already reads Python's expression lists as tuples wherever one is meant.
- **The corpus.** Of 2194 `.yag` files under `conformance/` and `crates/` at a6f45d3e, 52 write
  `dict[K, V]` in annotations (72 occurrences) and none writes `dict[(K, V)]`. The parenthesized
  index appears only for array axes, `g[(i, j)]` (23 files).
- **Lookahead.** After `[` and the first `expr`, `]` ends an index, `:` starts a slice (the
  existing factoring) and `,` continues a tuple. No other rule takes a `,` inside the brackets,
  so the choice stays one token. The repository checks the grammar with the Earley recognizer
  (`yan-ebnf`), the decoder's masks and the structure checks (no left recursion, closed GBNF and
  llguidance output). This RFC found no LL(1) or LALR table builder in the repository, though
  13.2 says CI builds one.

## Decisions

### D1: a comma list in a subscript is a tuple written bare

A subscript holds a slice, or one expression or more separated by commas: `"[" (expr {"," expr}
| slice) "]"` in `postfix`, and `"[" expr {"," expr} "]"` in `place`. Two expressions or more are
a tuple written without parentheses, so `d[1, 2]` is `d[(1, 2)]`. On a generic call target the
tuple is the type-argument list, so `json.parse[dict[str, int]](s)` takes the type `dict[str,
int]`, spelled as in an annotation, and `Callable[[int], str]` is a type there too. A trailing
comma and a slice inside the list are E100. `xs[i](..)` stays an index then a call: what a
subscript means on a call target is decided by name lookup, as before, and the comma adds no
reading.

Options weighed:

- (a) Python's subscription rule for every subscript: a comma list is a tuple, and on a call
  target with type parameters it is a type-argument list. One spelling of a type everywhere
  (law 12, the annotation rule), the tree elaboration already reads, one more token decision at
  `,`, nothing new for the recognizer, decoder, `yan fmt` or raise beyond printing the tuple.
  Chosen.
- (b) A type list only in the index of a call target. The `[` comes before the `(` that makes
  the target a call, so the reader has to accept the list and refuse it afterwards when no `(`
  follows, or look past `]`, which breaks one-token lookahead. `d[1, 2]` and `d[(1, 2)]` would
  then differ, and a type value outside a call (`T = dict[str, int]`) would have no spelling.
  Rejected.
- (c) Keep the grammar and make `dict[(str, int)]` canonical. It works on main and needs only a
  raise arm, but writes a type two ways (`dict[str, int]` in an annotation, `dict[(str, int)]` in
  an index), against law 12, and no program in the corpus writes it. Models trained on Python
  write (a). Rejected.

Python also allows a slice inside the list (`a[1:2, 3]`) and a trailing comma (`a[1,]`). Neither
has a meaning in Yan Agent yet, so both stay refused and each spelling stays single.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: R1569

### D2: printing a tuple in a subscript

`yan fmt` keeps the form written: a bare tuple prints bare and a parenthesized tuple keeps its
parentheses. Raise prints a tuple index bare, so a codec call's `Map` type argument prints as
`dict[K, V]`, the `WireCall` mark is accepted, and the program of #2830 prints back as written.
Raise keeps the parentheses on an array's axes, `g[(i, j)]`, as before.

Bare is the canonical print because Python reads both forms as one tree, the corpus writes no
parenthesized index outside array axes, and the type argument must print as in an annotation.
Raise has no mark that records parentheses around an index, so a written `d[(1, 2)]` prints back
as `d[1, 2]`, the same tree; on main raise printed every tuple index in parentheses. The law 1 run (`tools/conform.py
--laws`) on main and on the fix differs only in this RFC's new cases, which pass law 1. A mark
for a parenthesized index is a follow-up.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: R1570

## Out of scope

- The canonical spelling of an array's axes stays `g[(i, j)]`. Printing them bare would change
  an existing case's expected text (`conformance/view/array_literals_yag_to_yag`), which is the
  lead's.
- Explicit generic application of a user function, `f[int](x)`, is E017 ("calling a value") on
  main with one type argument as with two, and is not changed here.
- The `yan grammar --as yag --format gbnf` snapshot (`conformance/cli/grammar-yag-gbnf`) was
  already stale on main and is an expected failure (#2402). Its `postfix` and `place` lines change
  with D1 when the lead refreshes it.

## Spec changes

- 13.2, the grammar's `postfix` and `place` rules, and the factorings: D1 (R1569).
- 13.2, after the factorings: D1 and D2, a paragraph on subscripts (R1569, R1570).
