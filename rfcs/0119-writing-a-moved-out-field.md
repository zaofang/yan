# 0119: Writing a field back after it was moved out

- Status: accepted
- Research: #1628 item 2, #1573 item 8
- Rows: filled in when accepted

## Summary

4.2 (Partial moves) makes a write to a field that was moved out E401: after `eat(h.s)`, `h.s = "z".upper()` is refused, and the only way back to a whole `h` is to rebuild it with a constructor. The rule was added (#1625) because the native drop elaboration had no case for it: the assignment dropped the old field, which was already gone, so native freed it twice. This RFC makes the write a re-initialization: it puts a value into the empty field without dropping anything, and once every moved-out path is written back the local is whole again. Moving a field out and putting a new value in is how a record is updated field by field, inside a loop as much as outside one, and it is what the same program means in Python. A write to a field that is moved out on some paths only needs a per-field drop flag, which #1628 item 1 needs for the same reason; D2 decides it and stages it behind that flag.

## Decisions

### D1: a write to a moved-out field re-initializes it

When a field path `p` of an owned local is moved out on every path reaching a write `p = e`, the write does not drop the old value (there is none) and leaves `p` initialized. When every path moved out of the local has been written back, the local is whole again: it can be read whole, moved whole, passed `sink`, and is dropped whole at its scope end in field order. A write inside a loop that follows the move in the same iteration leaves the field initialized at the back edge, so `for ...: eat(h.s); h.s = next()` is accepted.

Options:

1. Re-initialize (recommended). The write means what it says in Python and in the other languages with per-field moves; the drop elaboration has the fact it needs (the path is definitely moved), and no new run-time state is involved.
2. Keep E401 (status quo). Sound, but the program must rebuild the whole record, naming every other field, which is the boilerplate per-field moves exist to avoid.
3. Accept the write but keep the local partial until it is rebuilt. Removes the double drop but leaves a local that has every field and still cannot be read whole, which no reader would expect.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_01SJnkFw57Nxa3jfs4D1y1QnE6i3xEV1qHNXp9rzcuJfgE, 2026-11-30)
- Row: (R number once accepted)

### D2: a field moved out on some paths only

A write to a field that is moved out on some paths reaching it and initialized on others drops the old value only when it is still there. This needs a per-field drop flag at run time, set when the field is moved and cleared when it is written, the same flag #1628 item 1 needs to drop a remainder made under a branch or loop at its root's scope end. Until that flag exists the write stays E401 (today's rule), with a diagnostic note that the field may have been moved; the row for this item lands with the flag.

Options:

1. Drop flags, staged behind #1628 item 1 (recommended). The most general rule, the one a reader expects, and one mechanism for both gaps.
2. Make the maybe-moved write E401 permanently. Simpler, but a write after `if c: eat(h.s)` stays unwritable without an `else` branch that moves the field too.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_01SJnkFw57Nxa3jfs4D1y1QnE6i3xEV1qHNXp9rzcuJfgE, 2026-11-30)
- Row: (R number once accepted)

### D3: writes above or below a moved-out path

- A write to a path above a moved-out path (`h.a = x` after `h.a.b` was moved out) replaces the partial value: what is left of the old `h.a` (its remainder) is dropped, then `x` is stored, and `h.a` is initialized.
- A write below a moved-out path (`h.a.b = x` after `h.a` was moved out) stays E401: it writes into a field that holds no value.
- A write to a field of a local moved out whole stays E401, as today; the local is re-initialized only by assigning it whole.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_01SJnkFw57Nxa3jfs4D1y1QnE6i3xEV1qHNXp9rzcuJfgE, 2026-11-30)
- Row: (R number once accepted)

### D4: what does not change

Fields still cannot be moved out of a local whose type has a custom drop, is an extern handle, or is reached through a view, `Rc` or `Arc` (SQ13, E413), so none of these can be written back either. A `@linear` record (5.4) whose field was moved out is consumed; writing the field back makes it whole and owed again. Reading a field that is still moved out, or reading the local whole before every moved path is written back, stays E401.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_01SJnkFw57Nxa3jfs4D1y1QnE6i3xEV1qHNXp9rzcuJfgE, 2026-11-30)
- Row: (R number once accepted)

## Spec changes

4.2, Partial moves: the last sentence becomes "After a field is moved out, reading the local whole, or reading that field or a path through it, is E401 until the field is written back; a disjoint field stays readable. Writing a moved-out field re-initializes it without a drop, and a local whose moved-out fields are all written back is whole again (D1, D3, D4). A write to a field moved out on some paths only is E401 until per-field drop flags exist (D2)." R1086 is narrowed to reads and to the writes D2 and D3 keep as E401.

## Implementation notes

- `yan-check` already computes definitely and maybe moved per field; D1 turns a definite-moved write into a re-initialization of that path in the same analysis, and the whole-read check asks whether any path is still moved.
- Drop elaboration (`yan-opt/drops.rs`, "not covered yet: overwriting a field"): a write to a definitely moved path emits no drop. When the local becomes whole again, the remainder of the earlier `rest r except p` and the written fields rebuild the local (`r = R(p = new, other = _pN.other)`), so later drops and moves see one whole value and no second representation of the field state is kept (practice 12).
- D3's write above a moved path drops the remainder of the overwritten field, as a scope-end drop of that remainder would.
- Cases: a write-back then whole read on interpreter and native with `live: 0`; a move and write-back in a loop; a write above a moved path; E401 for a write below a moved path and for a maybe-moved write (until D2's flag).
