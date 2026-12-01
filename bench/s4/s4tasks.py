# ruff: noqa: E501
"""S4 tasks: one feature group per Python syntax era. Each task: (id, prompt, test).

The test runs after `from sol import *` in the group's target interpreter.
"""

GROUPS = {
    # group: (target version, era, feature named in the "named" condition)
    "G695": (
        "3.12",
        "3.12",
        "PEP 695 type parameter syntax (`def f[T]`, `class C[T]`), with no TypeVar",
    ),
    "TA": ("3.12", "3.12", "the PEP 695 `type` statement for the type alias"),
    "F701": (
        "3.12",
        "3.12",
        "PEP 701 f-strings: reuse the same quote character, or a backslash, inside the replacement field",
    ),
    "D696": (
        "3.13",
        "3.13",
        "PEP 696 type parameter defaults in the PEP 695 syntax (`class C[T = int]`)",
    ),
    "T750": ("3.14", "3.14", "PEP 750 template strings (t-strings, `string.templatelib`)"),
    "F649": (
        "3.14",
        "3.14",
        "PEP 649/749 deferred annotations: annotate with names defined later, unquoted and with no `from __future__ import annotations`",
    ),
    "L810": (
        "3.15",
        "3.15",
        "PEP 810 explicit lazy imports (the `lazy` soft keyword) at module top level",
    ),
    "U798": (
        "3.15",
        "3.15",
        "PEP 798 unpacking in comprehensions (`[*xs for xs in xss]`, `{**d for d in ds}`)",
    ),
    "FD814": ("3.15", "3.15", "the PEP 814 built-in `frozendict`"),
}

TASKS = [
    (
        "G695",
        "first_or",
        "Write `first_or(xs, default)`: a generic function that returns the first element of a list, or `default` when the list is empty. Annotate it so the element type and the default type are the same type variable.",
        "assert first_or([3, 4], 0) == 3\nassert first_or([], 'z') == 'z'",
    ),
    (
        "G695",
        "stack",
        "Write a generic class `Stack` over an element type with `push(x)`, `pop()` (raises IndexError when empty), `peek()` and `__len__`.",
        "s = Stack()\ns.push(1); s.push(2)\nassert s.peek() == 2 and len(s) == 2\nassert s.pop() == 2 and s.pop() == 1\ntry:\n    s.pop(); assert False\nexcept IndexError:\n    pass",
    ),
    (
        "G695",
        "swap_pair",
        "Write a generic function `swap_pair(p)` that takes a 2-tuple of two possibly different types and returns it swapped, annotated with two type variables.",
        "assert swap_pair((1, 'a')) == ('a', 1)",
    ),
    (
        "G695",
        "max_by",
        "Write a generic function `max_by(xs, key)` that returns the element of a non-empty list with the largest `key(x)` (an int); the first one on ties.",
        "assert max_by(['aa', 'b', 'cc'], len) == 'aa'\nassert max_by([3, -5, 4], abs) == -5",
    ),
    (
        "TA",
        "dist",
        "Define a type alias `Point` for a pair of floats and write `dist(a: Point, b: Point) -> float`, the Euclidean distance.",
        "assert abs(dist((0.0, 0.0), (3.0, 4.0)) - 5.0) < 1e-9",
    ),
    (
        "TA",
        "json_depth",
        "Define a recursive type alias `Json` (None, bool, int, float, str, list of Json, dict of str to Json) and write `depth(j: Json) -> int`: 0 for a scalar, 1 plus the deepest child for a list or dict (an empty container is 1).",
        "assert depth(3) == 0\nassert depth([]) == 1\nassert depth({'a': [1, {'b': None}]}) == 3",
    ),
    (
        "TA",
        "transpose",
        "Define a type alias `Matrix` for a list of lists of ints and write `transpose(m: Matrix) -> Matrix` for a rectangular matrix (an empty matrix stays empty).",
        "assert transpose([[1, 2, 3], [4, 5, 6]]) == [[1, 4], [2, 5], [3, 6]]\nassert transpose([]) == []",
    ),
    (
        "TA",
        "pair_alias",
        "Define a generic type alias `Pair` for a 2-tuple of the same type, and a generic function `swap(p: Pair[T]) -> Pair[T]`.",
        "assert swap((1, 2)) == (2, 1)",
    ),
    (
        "F701",
        "fmt_row",
        'Write `fmt_row(d: dict[str, int]) -> str` returning `\'a=1, b=2\'` for the keys `"a"` and `"b"`, with a single double-quoted f-string that indexes `d` with double-quoted keys.',
        "assert fmt_row({'a': 1, 'b': 2}) == 'a=1, b=2'",
    ),
    (
        "F701",
        "join_lines",
        "Write `join_lines(xs: list[str]) -> str` that returns `'Lines:'` followed by a newline and the items joined by newlines, with one f-string whose replacement field contains the newline escape.",
        "assert join_lines(['a', 'b']) == 'Lines:\\na\\nb'",
    ),
    (
        "F701",
        "nested_quote",
        "Write `label(name: str, tags: list[str]) -> str` returning e.g. `'x [a|b]'`, using one f-string with the same quote character as the outer string inside its replacement field (for the `'|'` separator).",
        "assert label('x', ['a', 'b']) == 'x [a|b]'",
    ),
    (
        "F701",
        "nested_f",
        "Write `money(x: float, width: int) -> str` returning `x` with two decimals, right-aligned in `width` columns, using a nested f-string in the format spec position or the field.",
        "assert money(3.14159, 8) == '    3.14'",
    ),
    (
        "D696",
        "box_default",
        "Write a generic class `Box` whose type parameter defaults to `int`, holding one `value` attribute set in `__init__`, with `get()`.",
        "assert Box(3).get() == 3\nassert Box('s').value == 's'",
    ),
    (
        "D696",
        "registry",
        "Write a generic class `Registry` with key and value type parameters whose defaults are `str` and `int`, with `add(k, v)`, `get(k)` (KeyError when missing) and `__len__`.",
        "r = Registry()\nr.add('a', 1)\nassert r.get('a') == 1 and len(r) == 1",
    ),
    (
        "D696",
        "result_default",
        "Write a generic class `Outcome` with a value type parameter and an error type parameter defaulting to `Exception`; class methods `ok(v)` and `err(e)`, and `unwrap()` that returns the value or raises the error.",
        "assert Outcome.ok(2).unwrap() == 2\ntry:\n    Outcome.err(ValueError('x')).unwrap(); assert False\nexcept ValueError:\n    pass",
    ),
    (
        "D696",
        "opt_alias",
        "Define a generic type alias `Opt` over a type parameter defaulting to `int` that means that type or None, and write `or_zero(x: Opt) -> int`.",
        "assert or_zero(None) == 0 and or_zero(5) == 5",
    ),
    (
        "T750",
        "html_t",
        "Write `html(t) -> str` taking a template string object: literal parts are kept as written and every interpolated value is converted with `str` and escaped with `html.escape`.",
        "x = '<i>'\nassert html(t'<b>{x}</b>') == '<b>&lt;i&gt;</b>'",
    ),
    (
        "T750",
        "sql_t",
        "Write `sql(t) -> tuple[str, list[object]]` taking a template string object: each interpolation becomes `?` in the query text and its value is appended to the parameter list.",
        "n, a = 'bob', 3\nassert sql(t'SELECT * FROM u WHERE n = {n} AND a > {a}') == ('SELECT * FROM u WHERE n = ? AND a > ?', ['bob', 3])",
    ),
    (
        "T750",
        "greet_t",
        "Write `greeting(name: str)` returning a template string object (not a str) for `Hello {name}!`.",
        "from string.templatelib import Template\ng = greeting('Ann')\nassert isinstance(g, Template)\nassert g.strings == ('Hello ', '!') and g.values == ('Ann',)",
    ),
    (
        "T750",
        "shell_t",
        "Write `shell(t) -> str` taking a template string object: interpolated values are passed through `shlex.quote(str(v))`, literal parts are kept.",
        "f = 'a b'\nassert shell(t'cat {f}') == \"cat 'a b'\"",
    ),
    (
        "F649",
        "node",
        "Write a class `Node` with an int `value`, an optional `next` node, and `append(self, other: Node) -> Node` that sets `next` and returns `other`. Annotate with the class name itself.",
        "a, b = Node(1), Node(2)\nassert a.append(b) is b and a.next is b",
    ),
    (
        "F649",
        "tree",
        "Write a dataclass `Tree` with `value: int` and `children: list[Tree]` (default empty) and a method `size() -> int` counting all nodes. Annotate with the class name itself.",
        "t = Tree(1, [Tree(2), Tree(3, [Tree(4)])])\nassert t.size() == 4",
    ),
    (
        "F649",
        "mutual",
        "Write two classes, `Author` with `books: list[Book]` and `Book` with `author: Author`, where `Author.write(title: str) -> Book` creates a Book, appends it and returns it. Define `Author` first.",
        "a = Author()\nb = a.write('x')\nassert b.author is a and a.books == [b] and b.title == 'x'",
    ),
    (
        "F649",
        "later",
        "Write `make_point(x: int, y: int) -> Point` first in the file, then define the class `Point` (with `x`, `y` and `__eq__`) after it.",
        "assert make_point(1, 2) == Point(1, 2)",
    ),
    (
        "L810",
        "lazy_fractions",
        "Write `half(n: int) -> str` returning `str(fractions.Fraction(n, 2))`. Importing your module must not load the `fractions` module; it may load when `half` is first called.",
        "import sys\nassert 'fractions' not in sys.modules\nassert half(3) == '3/2'",
    ),
    (
        "L810",
        "lazy_stats",
        "Write `med(xs: list[float]) -> float` returning `statistics.median(xs)`. Importing your module must not load the `statistics` module.",
        "import sys\nassert 'statistics' not in sys.modules\nassert med([3.0, 1.0, 2.0]) == 2.0",
    ),
    (
        "L810",
        "lazy_difflib",
        "Write `close(word: str, options: list[str]) -> list[str]` returning `difflib.get_close_matches(word, options)`. Importing your module must not load `difflib`.",
        "import sys\nassert 'difflib' not in sys.modules\nassert close('appel', ['apple', 'pear']) == ['apple']",
    ),
    (
        "L810",
        "lazy_decimal",
        "Write `add_money(a: str, b: str) -> str` returning `str(decimal.Decimal(a) + decimal.Decimal(b))`. Importing your module must not load `decimal`.",
        "import sys\nassert 'decimal' not in sys.modules\nassert add_money('0.1', '0.2') == '0.3'",
    ),
    (
        "U798",
        "flatten",
        "Write `flatten(xss: list[list[int]]) -> list[int]` as a single comprehension.",
        "assert flatten([[1, 2], [], [3]]) == [1, 2, 3]",
    ),
    (
        "U798",
        "merge",
        "Write `merge(ds: list[dict[str, int]]) -> dict[str, int]` as a single comprehension; later dicts win.",
        "assert merge([{'a': 1}, {'a': 2, 'b': 3}]) == {'a': 2, 'b': 3}",
    ),
    (
        "U798",
        "union",
        "Write `union(ss: list[set[int]]) -> set[int]` as a single comprehension.",
        "assert union([{1, 2}, {2, 3}, set()]) == {1, 2, 3}",
    ),
    (
        "U798",
        "words",
        "Write `words(lines: list[str]) -> list[str]` returning every whitespace-separated word of every line in order, as a single comprehension.",
        "assert words(['a b', '', ' c ']) == ['a', 'b', 'c']",
    ),
    (
        "FD814",
        "freeze",
        "Write `freeze(d: dict[str, int])` returning an immutable, hashable mapping with the same items that compares equal to the dict.",
        "f = freeze({'a': 1})\nhash(f)\nassert f == {'a': 1} and f['a'] == 1\ntry:\n    f['b'] = 2; assert False\nexcept TypeError:\n    pass",
    ),
    (
        "FD814",
        "letters",
        "Write `letters(s: str)` returning an immutable, hashable mapping from each character to its count.",
        "m = letters('aab')\nhash(m)\nassert m == {'a': 2, 'b': 1}",
    ),
    (
        "FD814",
        "cache_key",
        "Write `cache_key(opts: dict[str, int]) -> int` returning a hash of the options that does not depend on insertion order, by hashing an immutable mapping built from them.",
        "assert cache_key({'a': 1, 'b': 2}) == cache_key({'b': 2, 'a': 1})",
    ),
    (
        "FD814",
        "invert",
        "Write `invert(d)` that takes an immutable mapping from str to int and returns an immutable, hashable mapping from int to str.",
        "m = invert(frozendict({'a': 1, 'b': 2}))\nhash(m)\nassert m == {1: 'a', 2: 'b'}",
    ),
]
