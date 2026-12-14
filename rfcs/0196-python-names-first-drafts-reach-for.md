# 0196: Python names first drafts reach for

- Status: accepted
- Research: the bench drafts and probes below, on main 58b55131, 2026-12-14 (#3201); decision
  #3647
- Rows: R1464 (D2); D1's rows land with its implementing PR

## Summary

Of the 67 tasks where the Python arm passed on the first reply and the yag arm did not (#3182 live
rerun, 2026-12-09), 20 failed on a name a Python author reaches for. RFC 0189 recovered the `iter`
cases. This RFC settles the rest. Most already get a fix hint that names the Yan form, and stay as
they are. Two do not: `re.findall` reads with a different result than Python's, silently, and
`str.isascii` is missing with no hint.

## Evidence

First-round E200 and E203 reports in `bench/r567/results/s1-live-2026-12-09` (branch
claude/eloquent-ride-qbawio), counted once per task, and what `yan check` on main 58b55131 reports
for the same call:

| Name written | Tasks | Yan today |
|---|---|---|
| `t.parse_int()` on an item of `re.findall` | 4 (mbpp_832: glm, qwen, gpt, kimi) | E203 `Match` has no `parse_int`, hint `m.text().parse_int()` |
| `heapq.heapify`, `heappop` | 2 | E200, hint names `heap(xs)` and its methods |
| `x.round()` on a `float` | 2 | E203, hint names `round(x)`, ties to even |
| `s.isdecimal()` | 1 | E203, hint names `s.isdigit()` |
| `s.isascii()` | 1 | E203, no hint |
| `c.ord()`, `n.to_string()`, `n.to_str()` | 3 | E203, hints name `ord(c)` and `str(n)` |

Probe on the same commit, lenient `yan run`:

```
for t in re.findall(r"\d+", "a12b3"):
    print(t)
print(re.findall(r"(\d)x", "1x2y3x"))
```

prints `Match(whole='12', ...)`, `Match(whole='3', ...)` and a list of two `Match` values. Python
prints `12`, `3` and `['1', '3']`. N35 (R806) and N34 (R928) read `findall` as `find_all`, which
returns `list[Match]`. The reader accepts the Python name and gives it another result, and the
difference reaches output without an error.

Python's `re.findall` (Python 3.12 library reference, `re` module): "Return all non-overlapping
matches of pattern in string, as a list of strings or tuples ... If there are no groups, return a
list of strings matching the whole pattern. If there is exactly one group, return a list of strings
matching that group. If multiple groups are present, return a list of tuples of strings matching the
groups." A group that did not take part gives `""`. `re.finditer` yields match objects, which
`find_all` already matches. `str.isascii` (Python 3.7): true when the string is empty or every
character is ASCII, U+0000 to U+007F.

## Decisions

### D1: `findall` returns what Python's returns

Options: (a) keep `list[Match]` and rely on the hint; (b) read `findall` as a new method
`find_all_text(s) -> list[str]` with Python's result for a pattern with at most one group, whose
precondition rejects two or more groups; (c) (b) plus tuples for two or more groups when the pattern
is a literal.

(a) keeps a silent divergence: printing, comparing or joining the items gives Match text where
Python gives the match, and only a type error elsewhere catches it. The lenient reader exists to
read Python as Python (14.4); a Python name with a different result defeats it. (c) gives one call
two result types chosen by the pattern's text, which no other Yan call does, and a pattern that is
not a literal still needs the (b) rule. Two or more groups were absent from all 7 models' drafts.

Recommendation (b). `regex.Regex` gains `group_count() -> int` (capturing groups, named ones
included) and `find_all_text(self, s) -> list[str]` with `pre self.group_count() <= 1`: each item is
the whole match when the pattern has no group, else group 1, `""` when it did not take part. N34 and
N35 read `findall` as `find_all_text`; `finditer` stays `find_all`. A literal pattern with two or
more groups fails its `pre` at check time (8.5), and the message names `find_all` with
`m.group(i)`.

- Decision: accepted 2026-12-14 under standing acceptance (#2437)
- Row: numbered in the implementing PR (#3649). Three existing cases pin today's `list[Match]`
  result (`n35_re_module.yag`, `n34_char_str_regex.yag`, `view/lenient_aliases_yag_to_yag`);
  changing them is the lead's (#3648).

### D2: `str.isascii`

Add `str.isascii() -> bool`, true when every char is ASCII, so also for `""`. It maps to Python's
method exactly and costs one line: a string is ASCII exactly when its UTF-8 byte length equals its
char count.

- Decision: accepted 2026-12-14 under standing acceptance (#2437)
- Row: R1464

### D3: no `float.round()` method

`x.round()` is Rust's spelling, and Rust's `f64::round` rounds ties away from zero, while Yan's
`round(x)` rounds ties to even as Python does (IEEE 754 roundTiesToEven). A method under the same
name with either rule gives one name two meanings next to `math.round` (ties away) and
`math.roundeven`. The E203 hint already names `round(x)`. No change.

- Decision: accepted as written, 2026-12-14
- Row: none

### D4: the rest keep their hints

`heapq` (Yan has a `heap` type with `push`, `pop`, `peek`), `isdecimal` (Python's means any Unicode
decimal digit; Yan's `isdigit` is ASCII `0` to `9`, so an alias would differ outside ASCII),
`Match.parse_int` (no such Python method; with D1 the item is a `str`), `ord` and `to_str`/
`to_string` on numbers (RFC 0194 already reads the last two as `str(x)` in Yan Agent). Each E200 or
E203 already carries a habit note naming the Yan form. No change.

- Decision: accepted as written, 2026-12-14
- Row: none

## Spec changes

- 17.3, `std.text`: `isascii` beside the `str` predicates (D2).
- 17.3, `regex`: `group_count` and `find_all_text` (D1).
- 14.4, N34 and N35 rows: `findall` reads as `find_all_text`, `finditer` as `find_all` (D1).
