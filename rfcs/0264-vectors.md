# 0264: `Vec[N, S]` and `std.simd`

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-01)
- Research: none; the evidence is in the items
- Rows: R1673, R1674, R1675

## Summary

11.3 has a fixed-width vector of scalars with lane arithmetic, comparisons, masks, `select`, reductions,
shuffles, loads and stores (R386), and names none of them. This gives each its name and its meaning, and
says what a vector is in Yan Core (#4834).

## Decisions

### D1: what a vector is below Yan

Options: (a) a vector type in Yan Core, in MIR and in each backend; (b) the tuple of its lanes, with each
operation the scalar one on every lane.

(a) needs a type, a layout and some forty operations in the interpreter, the checked machine, Cranelift and
LLVM, each of which can differ from the scalar operation it stands for. (b) has nothing to differ: strict
IEEE lane operations are the scalar operations. What (b) could lose is speed, so it was measured first. A dot
product over a record of four floats, built with `yan build --release` at 52d7644 on 2027-01-01, has
`vmulpd` and `vaddpd` on whole registers, as LLVM joins equal scalar operations that stand side by side.

Target intrinsics inside `unsafe` need a register to name, and will bring a vector type to the release
backend only.

- Decision: (b), 2027-01-01
- Row: R1673

### D2: lanes and scalars

`N` is 2, 4, 8, 16, 32 or 64, the widths that processors have and that R382 folds by. `S` is an integer or a
float that a processor has in a register, or `bool` for a mask. `bigint` and the 128-bit types have no lanes
anywhere. Every other `N` or `S` is refused.

- Decision: as above, 2027-01-01
- Row: R1673

### D3: `==` on vectors

Options: (a) a mask, as in GLSL and numpy; (b) one `bool`, whether all lanes are equal.

Yan's `==` gives a `bool` for every type, and `if v == w` and `List[Vec[4, int]].contains(v)` rest on that.
Rust's portable SIMD and Swift's `SIMD4` chose (b) for the same reason. The lane comparisons are the methods
`eq`, `ne`, `lt`, `le`, `gt` and `ge`, which give a mask. `<` on vectors is refused (E221), as a vector has
no order.

- Decision: (b), 2027-01-01
- Row: R1674

### D4: reductions

A float `reduce_sum` or `reduce_product` takes the fixed tree of 9.3 over the lanes. So `v.reduce_sum()` is
the `sum` of the list of its lanes, bit for bit. An integer `reduce_sum` is exact and checked once, as `sum`
is (R1409), so whether it panics does not depend on the order. Options were left to right, which no processor
does, and an order that the target chooses, which 11.3 forbids.

- Decision: as above, 2027-01-01
- Row: R1674

### D5: loads and stores

`simd.load(xs, i)` reads `xs[i]` to `xs[i + N - 1]` and `simd.store(&xs, i, v)` writes them. A run that is
not inside `xs` panics with kind `bounds`, and a store that panics has written nothing. Options were to give
the lanes that exist and zeros for the rest, which hides the error, and a second function for a part of a
vector, which can come later.

- Decision: as above, 2027-01-01
- Row: R1675

### D6: indexes into a vector

`v[k]`, `v.with_lane(k, x)` and `v.shuffle([..])` take literal lane numbers, checked while compiling. A lane
chosen at run time is a list's job: no processor picks one without going through memory.

- Decision: as above, 2027-01-01
- Row: R1673

### D7: stage 0

11.3 had no vector at stage 0, when a vector was to be a register of the target. Under D1 it is a tuple, and
a function that uses one gives the same value while compiling as it does at run time. Options: (a) refuse,
which needs a search of everything that a stage-0 run reaches, to keep out what it can already compute;
(b) allow.

- Decision: (b). Target intrinsics stay out of stage 0. 2027-01-01
- Row: R1673

## Spec changes

11.3, rows R1673 to R1675.
