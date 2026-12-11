# 0188: Evaluation order

- Status: accepted
- Research: the probes and prior art in this RFC, main 26ecfcc, 2026-12-11 (#3360)
- Rows: filled in when the rows are numbered

## Summary

The spec says in what order an f-string runs its parts (R478) and that an augmented assignment
binds its target once (R457), and nothing else about evaluation order. The compiler mostly runs
expressions left to right, as Python does, with two exceptions that an agent writing Python would
not expect. On main 26ecfcc, with interp, cranelift and machine agreeing:

```
def tick(var log: list[str], s: str) -> int:
    log.append(s)
    return len(log)

def three(a: int, b: int = 7, c: int = 9) -> int:
    return a * 100 + b * 10 + c

pub def main() uses io:
    log: list[str] = []
    n = three(c=tick(&log, "c"), a=tick(&log, "a"))
    io.print(f"{n} {log}")            # 172 ['a', 'c']; Python: 271 ['c', 'a']
    log = []
    arr = [0, 0, 0]
    arr[tick(&log, "i")] = tick(&log, "v")
    io.print(f"{arr} {log}")          # [0, 2, 0] ['i', 'v']; Python: [0, 0, 1] ['v', 'i']
```

Keyword arguments, in calls and record constructors, ran in parameter order, not the order written.
A plain assignment ran its target's indexes before its value, though a tuple assignment runs its
whole right side first (R216, the swap `xs[i], xs[j] = xs[j], xs[i]`), so the two forms disagreed.
The same holds for Yan's labelled arguments and assignments. E210 makes keyword arguments common:
a callee with three or more parameters that share a type takes them by keyword (R800).

This RFC states the order for both surfaces and makes the compiler follow it.

## Probes

Each line below ran on interp, cranelift and machine at main 26ecfcc; all three agreed.

| Form | Yan Agent before | Python |
|---|---|---|
| operands `f() + g() * h()` | f, g, h | same |
| list, tuple and dict displays, a key before its value | left to right | same |
| f-string parts (R478) | left to right | same |
| `x if c else y` | c first | same |
| slice `xs[lo():hi()]` | lo, hi | same |
| receiver and arguments `r().m(a())` | r, a | same |
| index `r()[i()]` | r, i | same |
| comprehension element per item | in item order | same |
| positional arguments | written order | same |
| keyword arguments, calls and constructors | parameter order | written order |
| default `b: int = g()` | at the call, after the written arguments | at definition |
| `t[i()] = v()` | i, v | v, i |
| `t[i()] += v()` | i, v, i again (#3489) | i, v, once |
| `t[i()], t[j()] = v(), w()` | v, w, i, j | same |

Python's default runs once, at definition. Yan's runs at each call and that is not in question here.

## Prior art

- Python, reference 6.16: "Python evaluates expressions from left to right. Notice that while
  evaluating an assignment, the right-hand side is evaluated before the left-hand side." 7.2.1:
  in an augmented assignment "the target is only evaluated once", before the value.
- C#, programming guide, named and optional arguments: arguments are evaluated "in the order in
  which they appear in the argument list, not the parameter list". Scala (SLS 6.6.1) and Kotlin
  evaluate named arguments in call-site order too, through temporaries.
- D evaluates named arguments in parameter order. In the D forum thread on it (March to April
  2025), Timon Gehr argued that D differs from C# and Python there "for no good reason".
- Swift requires labels in declaration order, so the question does not arise there.
- Rust, reference, assignment expressions: "the assigned value operand is evaluated first, followed by the assignee
  expression". The place is borrowed mutably only for the store, so `v[i] = v.len()` compiles.
  Compound assignment on primitives evaluates the value first as well.
- Java (JLS 15.26.1), C# and JavaScript evaluate an assignment's target subexpressions before the
  value.

## Decisions

### D1: arguments run in the order written

Options: (1) parameter order, as now; (2) the order written, with defaults after, in parameter
order. Python, C#, Kotlin and Scala take (2), and D's (1) is argued against in its own forum. An agent writes `f(c=x(), a=y())` expecting Python, and the reordering is invisible in
the source. Recommended: (2). A default for a parameter the call leaves out runs after every
written argument, in parameter order. Making a closure runs nothing, so where a lambda argument's
closure is made is not observable and the compiler may make it last.

- Decision: option 2, under standing acceptance (#2437), 2026-12-11, #3499.

### D2: an assignment runs its value first

Options: (1) the target's subexpressions first, as now and as Java, C# and JavaScript do; (2) the
value first, then the target's subexpressions left to right, then the store, as Python and Rust do.
(2) is what an agent writing Python expects, matches Yan's own tuple assignment, and matches Rust's
reason that matters for ownership: the target place is an exclusive access, and running the value
first lets it read the container before that access starts. Recommended: (2).

- Decision: option 2, under standing acceptance, 2026-12-11.

### D3: an augmented assignment runs its target once, then its value

This is R457's single `inout` access and Python 7.2.1. #3489 fixes the one place the compiler ran
an index twice. The row states the order beside D2's.

- Decision: as stated, under standing acceptance, 2026-12-11.

### D4: everything else is left to right as written

Operands, displays (a key before its value), a receiver before its arguments, a base before its
index, a slice's bounds in order, and `x if c else y` with its condition first. This is what the
compiler does and what Python specifies. `and`, `or` and the conditional run only the parts they
choose.

- Decision: as stated, under standing acceptance, 2026-12-11.

## Spec changes

- 14.1: a new paragraph, Evaluation order, with D1 to D4.
- 15.3: Calls and Bindings point to it for Yan's labelled arguments and assignments.

## Non-goals

When a default runs (Yan: at each call) and the order of a `match` extractor (15.3 leaves it
unspecified) stay as they are.
