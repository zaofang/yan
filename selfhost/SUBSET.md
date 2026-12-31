# The subset of Yan that compiler sources use

The compiler written in Yan uses only what this table lists (R1044, RFC 0082 D3). A feature is
listed with a run case that every backend runs, so the compiler never leans on something no check
covers. `tools/selfhost_subset.py` reads the table and checks the sources under `selfhost/`; its
test runs in CI.

A feature enters with one pull request: the case, the row here, and the word it needs in the check.

| Feature | Run case |
| --- | --- |
| Records, sums, recursive sums, `match` that moves parts out | `conformance/yn/run/selfhost/recursive_sums_move_and_par_in_order.yn` |
| `par for`, results in order | `conformance/yn/run/selfhost/recursive_sums_move_and_par_in_order.yn` |
| Newtypes, generic functions, lists as arenas with index handles | `conformance/yn/run/selfhost/index_tree_by_handle.yn` |
| `Map`, `Set`, derived `Eq` and `Hash` | `conformance/yn/run/selfhost/map_and_set_interning.yn` |
| `str`, `char`, `Bytes`, `Path`, `fs` | `conformance/yn/run/selfhost/chars_bytes_path_and_fs.yn` |
| `fail`, `else`, `?`, `inout` parameters | `conformance/yn/run/selfhost/failures_traits_and_closures.yn` |
| Traits, bounds, generic sums, closures, module constants | `conformance/yn/run/selfhost/failures_traits_and_closures.yn` |
| Views | `conformance/yn/run/ownership/closure_returned_from_view.yn` |
| `or` patterns, list patterns | `conformance/yn/run/ownership/or_pattern_binders_owned_fields.yn`, `conformance/yn/run/match/slice_patterns_cover_lists.yn` |
| Integers of a width, checked and explicit conversions | `conformance/yn/run/numbers/checked_cast.yn`, `conformance/yn/run/numbers/explicit_conversions.yn` |
| `i128`, the bits of a float, text to a float | `conformance/yn/run/selfhost/wide_numbers_and_float_bits.yn` |
| `env` arguments | `conformance/yn/run/replay_env_ops.yn` |
| Under `ffi/` only: `unsafe`, `Ptr`, extern blocks | `conformance/yn/run/stage0/ffi/extern_scalar_calls.yn`, `conformance/yn/run/stage0/ffi/c_string_locals.yn` |

Not in it, and refused by the check: `Rc`, `Arc`, `Weak`, `Mutex`, `RwLock`, `Cell`, `RefCell`,
atomics, actors, channels, `nondet`, the wall clock and random numbers. Floats are only read, kept as
their bits and printed; the compiler computes with none.
