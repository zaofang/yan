# 0261: Where a subscript runs, and its `pre`

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-01)
- Research: none; the evidence is in the items
- Rows: R1667, R1668

## Summary

4.4 says that a subscript is inlined at each use and when the code after its `yield` runs. It does not say
when the code before the `yield` runs, and the compiler ran it before the whole statement (#5155). It also
gives a subscript the header of a function, which has `pre` clauses, and nothing checked them (#5151).

## Decisions

### D1: when the code before the `yield` runs

Options: (a) before the statement, which is what the compiler did; (b) where the use is evaluated.

Under (a) `n > 5 and g.cell(next(&n)) > 0` changes `n` where `n` is 0, and `next(&n) + g.cell(n)` reads `n`
too early. Every other expression of Yan runs its operands from left to right, and `and`, `or` and `if` run
only what they reach (14.1), so a reader takes `g.cell(n)` for a call and gets another program. (b) has no
such case. It is also what Swift does for the `_read` accessor of a subscript, and Hylo for its subscripts:
the accessor runs up to its `yield` at the point of the access.

As the target of an assignment the use comes after the assigned value, as the index of a list does.

A use whose subscript has code after the `yield`, or that is lent or written, still needs its statement. The
compiler refuses such a use (E017) where it is not always reached, or where a call beside it could change
what it reads.

- Decision: (b), 2027-01-01
- Row: R1667

### D2: the `pre` of a subscript

Options: (a) check it at each use; (b) refuse a clause on a subscript.

(b) is honest, but a place behind a handle or an index has a condition more often than a function does, and
without the clause its reader gets a panic from inside the body. (a) is what 4.4 says: the header of a
function. The check runs after the arguments and before the body, with the panic kind and the enforcement
levels that a function has (8.5).

A `post` names a result, and a place has none to speak of until the statement has used it. `decreases` has
no meaning without recursion, which R1635 refuses, and a `cost` counts a call. They are refused (E017) until
something needs them.

- Decision: (a) for `pre`, and the other clauses are refused, 2027-01-01
- Row: R1668

## Spec changes

4.4, rows R1667 and R1668.
