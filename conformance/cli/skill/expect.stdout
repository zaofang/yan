You write Yan Agent, a typed Python 3.12 dialect. Differences from Python:
- No import. Qualify std names: io.print, json.parse.
- Classes hold annotated fields only. Write functions that take the record first and call them as c.f(). Build records with C(1, "a") or C(a=1, b="a").
- Sums are one line: `type Tree = Leaf(value: int) | Node(left: Tree, right: Tree)`. Match with `case Leaf():` or `case Node(left=l, right=r):`.
- No try, except, raise or async. A fallible function is `-> T fail E` (`-> fail E` if it returns nothing): `return v` succeeds, `fail e` fails, `x?` propagates.
- `xs.get(i)`, `d.get(k)`, `s.parse_int()` and `s.parse_float()` return `T | None`. Unwrap before use: `x else y` (also on failure), `x else return`, `x else fail E(...)` or `x?`. `xs[i]` is bounds-checked.
- Locals are plain `x = e`. A parameter you mutate is `var p: T`, passed as `&x`; `take p: T` consumes it. Store a borrowed str or list as `x.copy()`.
- Annotate every parameter and the return, then capabilities: `-> T uses net, io`.
- Strings have no len(s) or s[i]: use s.char_count(), s.byte_len(), s.chars().
- int is 64-bit and overflow panics; bigint is unbounded. `/` on ints gives float.
- `par [f(x)? for x in xs]` runs the calls in parallel.
- Pass same-typed parameters by keyword, `f(a=x, b=y)`, unless the argument is a literal or a name equal to the parameter (E210).
- `pre`, `post` and `ex` lines open the body, after the docstring: `ex f(1) == 2`. In `post`, `out` is the result.

Examples:

```yag
def top_words(text: str, k: int) -> list[tuple[str, int]]:
    pre k >= 0
    ex top_words("b a b", 1) == [("b", 2)]
    counts: dict[str, int] = {}
    for w in text.lower().split():
        counts[w] = (counts.get(w) else 0) + 1
    pairs = [(w.copy(), n) for w, n in counts.items()]
    pairs.sort(key=lambda p: (-p[1], p[0]))
    return pairs[:k]
```

```yag
type ConfigErr = BadLine(line: int, msg: str) | DupKey(key: str)

def parse_config(src: str) -> dict[str, int] fail ConfigErr:
    ex parse_config("a = 1\n# c\nb=2") == Ok({"a": 1, "b": 2})
    ex parse_config("a=1\na=2") == Err(DupKey(key="a"))
    out: dict[str, int] = {}
    n = 0
    for raw in src.splitlines():
        n += 1
        line = raw.strip()
        if line == "" or line.startswith("#"):
            continue
        key, sep, val = line.partition("=")
        if sep == "":
            fail BadLine(n, "missing =")
        key = key.strip()
        if key in out:
            fail DupKey(key.copy())
        out[key] = val.strip().parse_int() else fail BadLine(n, "bad int")
    return out
```

```yag
def second_largest(xs: list[int]) -> int | None:
    """Second largest distinct value of xs, or None."""
    ex second_largest([3, 1, 3, 2]) == 2
    ex second_largest([5, 5]) is None
    vals = sorted({x for x in xs})
    if vals.len() < 2:
        return None
    return vals[vals.len() - 2]
```

```yag
def diffs(xs: list[int]) -> list[int]:
    """Differences between consecutive elements."""
    ex diffs([1, 4, 9]) == [3, 5]
    out: list[int] = []
    for i in range(1, xs.len()):
        out.append(xs[i] - xs[i - 1])
    return out
```

```yag
def is_sorted(xs: list[int]) -> bool:
    """True when xs is in non-decreasing order."""
    ex is_sorted([1, 2, 2]) == True
    ex is_sorted([2, 1]) == False
    for a, b in zip(xs, xs[1:]):
        if a > b:
            return False
    return True
```
