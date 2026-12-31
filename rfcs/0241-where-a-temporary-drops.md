# 0241: Where a temporary drops

- Status: accepted
- Research: none; the options are below
- Rows: R1588

## Summary

5.3 says temporaries drop "at end of statement". Drop elaboration dropped them at the end of the enclosing block, with the named locals. Nothing showed it until `drop` bodies ran (R1583): a lock or a descriptor made in passing, as in `match open_it()`, now stays held until the block ends, and one made for `let _ = f()` too (#1628). Doing what 5.3 says leaves two points open: which statement a condition belongs to, and how Yan Core, which has no expression statements, says where a statement ends.

## Decisions

### D1: conditions

The value `if number(open_it()) == 6` makes in its condition can drop before the branch runs or after the whole `if`. Options:

1. **Before the branch.** A condition is a `bool`, so no branch can hold a view of what it made. `while` needs this in any case: its condition runs again on each turn.
2. **After the `if`**, the literal reading. `if lock(m).ready` then holds the lock through both branches, and taking it again in one deadlocks.

C++ destroys the temporaries of a condition before the branch, and so does Rust for `if` and `while`. Rust kept those of `if let` to the end of the statement, and its 2024 edition shortened them because of such deadlocks. The subject of a `match` and the iterable of a `for` are different: the arms and the body view them, so those drop after the statement. The left operand of `and` and `or` decides whether the right one runs, so it is a condition too.

- Decision: option 1 (standing acceptance, #2437, 2026-12-30)
- Row: R1588

### D2: the end of a statement in Yan Core

Options:

1. **Read from the names.** A statement goes on while something it made is still read: a generated name, or the value a join point receives, bound since the temporary. It ends after the last such read. Core text and its hashes do not change.
2. **A `drop` statement written by elaboration.** Exact, but every such program's Core and hash change, and each reader of Core must fold it back.
3. **A scope statement in Core.** The same cost, and a new form for every pass.

- Decision: option 1 (standing acceptance, #2437, 2026-12-30). The names already carry the fact; the others would be a second representation of it.
- Row: R1588

A temporary whose drop runs no code is still freed when its block ends: when memory is freed is not observable (R385).

## Spec changes

5.4: when a temporary drops.
