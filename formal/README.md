# Formal core (Lean 4)

A Lean 4 model of Yan-K, the fragment of Yan Core text in RFC 0022, and from phase 1 on the proofs of
the formal core study. It never ships and nothing in the Cargo workspace depends on it (R680).

| File | What it is |
| --- | --- |
| `YanCore/Syntax.lean` | abstract syntax of Yan-K |
| `YanCore/Parse.lean` | a reader for the Yan-K subset of the 3.5 grammar, independent of `yan-core` |
| `YanCore/Eval.lean` | the executable semantics: `inout` as copy-in, copy-out; `par` in source order; panics at once. Every recursive function takes fuel, so all are total and can be reasoned about |
| `YanCore/Sem.lean` | the inductive (big-step) semantics: one judgment per interpreter function, no fuel |
| `YanCore/Step.lean` | one step of each interpreter function, in the form the rules use |
| `YanCore/Equiv.lean` | the semantics equals the interpreter (`invokeLoop_equiv`, `runsTo_of_runMainN`, `runMainN_of_runsTo`) and is deterministic (`RunsTo.det`) |
| `YanCore/Check.lean` | the E602 check: recursion needs `decreases` in a module with contracts |
| `YanCore/Views.lean` | the view rules of 4.5 (E414): `from` names `let` or `inout` parameters, a returned view borrows only what its `from` clause names, and no view is stored where it escapes; and the caller's borrow (E402, 4.5 with 4.3): no source is written or moved while a view of it is still to be read |
| `YanCore/Typing.lean` | the types of values (`VTy`) and the checker `Module.typeOk`, with its restrictions beyond 3.5 |
| `YanCore/Safety.lean` | T1, type safety: `t1` for the inductive semantics, `t1_fuel` for the interpreter at any fuel |
| `YanCore/Ref.lean` | the reference semantics: `inout` arguments are pointers into the caller's frame and `sink` transfers; callee variables are renamed apart into one shared environment; a view is an entry of `St.views`, its source's location and a char range, read through the table |
| `YanCore/RefViews.lean` | facts about the view table under each reference judgment: which steps add entries and which leave them alone |
| `YanCore/NoJump.lean` | a run of a right-hand side, a contract or a call never ends with a `jump`, so neither does a `let`, an assignment, an `assert` or a statement of a right-hand side (`execStmt_noJump`) |
| `YanCore/RefRet.lean` | the entry a `ret` hands back under each reference judgment: a body that ends with `ret` hands back the entry of a variable it returns, which holds the value (`rets_execBlock`) |
| `YanCore/VKeep.lean` | lemmas on `Stmt.vkeep`, `Block.vkeeps` and `Block.vsrcOk` (in `Typing.lean`), which say how long a view's source is kept unwritten under `Module.clean` |
| `YanCore/CleanStrict.lean` | `Module.clean_of_strict`: every module the earlier, stricter rule (`Module.cleanStrict`, in `Typing.lean`) passes passes `Module.clean` |
| `YanCore/T2.lean` | T2, forward: a copy-in, copy-out run of a clean module (`Module.clean`: the law of exclusivity, and closures passed on capture by copy or go by reference to a parameter the callee keeps, and `Fn.viewsClean` for views within a frame) is a reference run with the same outcome and output (`t2`, `t2_typed`) |
| `YanCore/T2Back.lean` | T2, converse and equivalence: a module ends under one semantics exactly when it ends under the other, and the runs agree (`t2_equiv`, `t2_equiv_typed`) |
| `Main.lean` | `yancore run FILE`, with the exit statuses of the conformance runner (0, 1, 101; 2 for unsupported), after the view rules and the caller's borrow; `yancore check FILE` runs the T1 checker, the view rules and the caller's borrow |
| `drt.py` | differential testing against `yan run` |

## Use

```
cd formal && lake build                       # needs elan; lean-toolchain pins the version
cargo build --release -p yan-cli
uv run python formal/drt.py cases             # conformance/yir/run on both, the borrow probes, T2's reach
uv run python formal/drt.py gen --count 1000 --seed 1 --keep /tmp/drt
uv run python formal/drt.py gen --count 300 --seed 1 --typecheck   # programs the T1 checker accepts
```

`cases` ends by sorting every conformance `pass` and `run` program `yan check` accepts by T2's
premise (#4336): `yancore clean` on its Yan Core form (a `.yir` file as it stands, a surface program
as `yan view --as yir` prints it) meets it (exit 0), is outside the model (exit 2) or breaks it
(exit 1). It prints the counts, how many of the first group `yancore check` also accepts (so
`t2_typed` applies), and the programs that break the premise. Each of those is listed in
`premise_allow.toml` with its issue and `expires`; a new one, an entry that no longer breaks it and
any other exit status fail the run.

`gen` writes random Yan-K programs over `i64`, a sum, a failure record, `inout`, `try` and `?`,
join points, loops, `par`, asserts, `requires` (a failed one is a `contract` panic), and recursive
functions, self or mutual, with `decreases` (E602 when it is left out of a module that has contracts, R940;
contract-free modules recurse without it). The model checks E602 before it runs, as `yan run` does (R901).
`ensures` clauses are emitted by default; `--no-ensures` turns them off. Each program also makes
string views: a `Str`, views of it, slices of them with `std.str_slices.slice_clamped`, a choice
between two views returned `from` both, and the chosen view's chars and their count; half the
time the `Str` is a `var` written after the views' last use, as the caller's borrow allows. Some
put the view in a tuple, an `Option` or a record, assign it to a field of a record, or append it
to a `List[StrView]` or, in a record, to a `List[Held]`, and read it back by a pattern, a `match`,
a field or an item read, so the holder carries the view's loan (RFC 0191 D4, RFC 0174 D6, #3162);
a few write the `Str` while the holder is still to be read, which both sides reject (E402). Each
prints branch markers and residues of its values, so two runs agree only if they took the same
path and computed the same numbers. A program either side reports as unsupported (exit 2) is
skipped. Any difference is a bug in one implementation or a gap
in the spec, and `--keep` saves the program.

## Phases

Phase 0 is the executable model and the differential tests. Phase 1 adds the inductive semantics,
proved equal to the interpreter: a derivation is the interpreter's result for all large enough fuel,
and every result the interpreter reaches without running out of fuel is derivable. T1 (type
safety) follows: a run of a module that `Module.typeOk` accepts ends normally, fails or panics, and
with fuel the interpreter can also only run out of fuel. It never reaches an unsupported construct
or a value of the wrong shape, and no `break`, `continue` or jump escapes its target. The checker is
stricter than 3.5 where the model chose so; the restrictions head `YanCore/Typing.lean`. `drt.py --typecheck`
counts the programs it accepts. It also checks E403 (4.1, `Fn.mutOk`): only a `var` of one name and
an `inout` parameter are assigned, whole or in part, no `let` (binding, binder, join point parameter
or parameter) is passed `inout`, in the body or in a contract (#3812): a `requires`, an `ensures`,
whose result `out` is not mutable either, or an `example` or `decreases` expression, which the
reader keeps for this check alone (`Fn.checks`, #3843), and a closure
writes through a capture by reference only a variable its maker may assign (#3806 item 6). `yan check`
refuses a place that a contract passes `inout` with E621, mutable or not (R1601), which the model does
not have. The reader takes only `let` join point parameters.

Phase 2 starts with T2 (no observable aliasing). `YanCore/Ref.lean` gives a second semantics in
which `inout` passes a pointer and `sink` moves, and T2 proves that for a module `Module.typeOk`
accepts and `Module.clean` passes, both semantics reach the same outcome and print the same output, and one ends exactly when
the other does. The only difference allowed is the text of an unsupported-construct message, which can
name a renamed variable. So `inout` as copy-in, copy-out is a sound model of passing by reference.
Places are keyed by binding (RFC 0191 D1, #3562 step 4e): a `let`, pattern or join point parameter
makes a new variable, which ends with its block, a loop body's with each iteration and a `par`
branch's with the `par` unless the `par` exports it. Both semantics keep one flat environment, so
the reader renames apart each binding of a name the function bound before, in scope or not
(`renameBinds`, `x%k`, #3134), before anything else reads the module. A name read before a
loop body or a branch rebinds it reads the outer variable, as `yan` does (R1462).
Closures (RFC 0121) come next, in three steps. The first is in: the reader lifts each closure body
to a function whose first parameters are its captures, a call of a closure in the function that
makes it becomes a direct call with the captures passed by their conventions, a closure passed on
is a value that carries its captures (`Arg.clos`), and a call through a parameter is
`Call.viaVar`. An `inout` capture is written back by the argument's write-back, so the model takes
a closure that captures by reference only when it is passed `inout`; the reader says so otherwise.
The second is typing with T1: a closure has the `Fn` type of its own parameters, result and
failure (R1200), the reader infers a closure's failure from its `?` and `fail` when none is
written, and a call through a variable takes the signature of its `Fn` type. T1 holds for every
module `Module.typeOk` accepts, closures included. The write-back of a closure's captures only
applies when the callee left a closure of the same function in place, so it never changes a
variable's type. The third step is T2 for closures, and its first part is in: `Module.clean`
admits a closure that captures by copy, and a call through a closure variable runs in the
reference semantics with the frame's `inout` captures in locations of a new frame and the caller's
`inout` arguments passed as pointers where the lifted function declares the parameter `inout`.
After the call the closure variable takes the final values of its `inout` captures, as in
`YanCore.Sem`. A `become` through a closure variable is unsupported in both semantics and
rejected by the checker. A closure that captures by reference is clean where it is made
(`Rhs.closure`), since each call of it there is a direct call that passes the captured variables
themselves. Closures passed on (`Arg.clos`) that capture by reference are now covered too (RFC
0121 D3): a call that passes one records, at the parameter's location in a side table of the
store, the locations of the captured variables, and a call through the parameter passes those
locations, so the callee writes the caller's variables as it runs. The table holds no values and
only the two call rules touch it, so no program can make, copy or see a pointer. `Module.clean`
admits such a closure when it is passed in a call of a function of the module to a parameter the
callee keeps (no part of the callee binds, assigns, passes `inout`, captures by reference or
`become`s it), its by-reference captures are not nullary variants, and each is named once among
all the call's arguments (the law of exclusivity, RFC 0121 D2, E402). A call through a closure
variable and a `become` still pass only closures that capture by copy. Each rule is a check on
syntax. Views with `from` (4.5) come next, in two steps. The first is in: `StrView`, the view of a
`Str`, with the std functions the elaborator calls on it (`std.text.view`, `std.text.of_view`,
`std.str_slices.slice_clamped` and `std.str_slices.char_count`), and `from` on a function. Both
semantics read a view as its chars, as the elaborator once copied it, so T1 and T2 hold with views
in. The reader declares the std sum `Option` (`Some { value }`, `None`) for slice bounds when the
module declares none. `YanCore.Views` checks the rules of 4.5 that the pointer reading needs, as
`yancore check` reports them (E414): `from` names `let` or `inout` parameters of type `Str` or
`StrView`, or `let` parameters of a record or sum that holds a closure and no view (a view of an
`inout` `Str` borrows the caller's variable, and an `inout` view the function re-points may still
return what the caller lent, #3049), a
function whose result holds a view has a `from` clause and returns only values whose sources it
names (found once per function from its bindings), no failure type holds a view, and an `inout`
parameter that holds a view is assigned only views that `let` or `inout` view parameters lent, never of a local or
of another parameter's own storage (R1433, #3716), and one that is a container (a list, record,
sum or tuple holding views) takes no view another parameter lends either (#3833). The caller sees
what such a store can do by the signature: E402 takes a direct call to carry its `let` arguments'
borrows to its `inout` arguments that may hold a view, save a list of views, which can take none
(`Rhs.inoutCarry`, #3162, #3833). The model is stricter than `yan check` on two such stores, which
`yan check` carries at the caller: a `sink` view and a closure's `let` view stored in an `inout`
list (`MODEL_STRICT` in `drt.py`). A closure
may capture a view (#3562 step 4e, #3272, R1416): it carries its captures' sources, a call of a
function of the module whose result may carry them carries what the closures it takes as
closure parameters carry, a parameter whose type shows a closure is passed on as itself (R1435)
while one that holds a closure only through a declared record or sum is lent only through `from`
(#3712), and a function whose result holds a closure returns only closures whose sources its
`from` clause names. E402
follows the same carries (`Rhs.carried`). A record or sum with a field that holds a view holds one itself, with one set of sources
for the whole (RFC 0174 D6): building it takes its fields' sources, and a field read or a record
pattern gives the whole's (#3049). The std `Option[T]` is typed in T1 (`Some { value: a }` or
`None`) and is such a sum, so slices type-check too. Tuples are in (#3562 step 1): T1 types `Tuple(..)` values and tuple patterns, a
tuple carries its items' sources, and a tuple pattern gives each name that may hold a view the
whole's sources, for E414 and the caller's borrow (E402), as RFC 0191 D4 says. T2's premise
left a tuple that holds a view to the strict rule (`Fn.copiesView`) until step 4d (below). Lists are in
(#3162): a `List[T]` is its items (`Value.list`), and T1 types `std.list.new[T]`, `std.list.len[T]`,
`std.list.append[T](inout xs, sink v)`, which the reader reads as `xs = std.list.append[T](let xs,
let v)`, and an item read `xs[i]` or `copy xs[i]`, by a `let` or an assignment, which it reads as
`std.list.at[T](let xs, let i)` (a `bounds` panic outside the list), with `T` from the type of
`xs` (`itemRead`); a read of a part of an item, `xs[i].f`, is an item read into a variable of its
own, then the part (`splitItem`). The reader writes an element type with arguments into the
function's name (`Ty.enc`, `Ty.dec`), so `List[Option[i64]]` and `List[Tuple(i64, i64)]` are
typed too (#3832; `listFn`, `listSig`). A
list carries what is appended to it, and an item read from it carries the list's sources, for
E402 (`Rhs.items`) and E414 (`rhsSrcs`): a list that holds a view of a local is not returned, nor
stored through an `inout` parameter, nor is a view another parameter lends stored in an `inout`
list (R1433), all E414; and no source is written while a list holding its view, or an item read
from one, is still to be read (E402). A `let` or `inout` parameter of type `List[StrView]` may be
named by `from`. `YanCore.Ref` reads a view in a list as the string it held, a copy E402 follows,
so a std function on lists is not `Rhs.opaque` and a function that uses one meets the relaxed rule.
A type with an argument that may hold a view, a list or tuple of records among them, may carry
one (`Ty.mayHoldView`). Not modelled: `std.list.get` (an `Option`). List views are in (#3831): `View[T]` (`std.list.view`, `std.slices.len`, `slice_clamped`, `slice_exact`, `bisect_left` and `bisect_right` on a `View[i64]` with an `i64` and no key, `count` and `contains` on a `View[i64]` with an `i64`, an item read) is a shared view a list holds by value, a copy E402 follows as it follows a view in a list; `MutView[T]` (`std.list.mut_view` of an `inout` list) is a unique view, which the reader rewrites to its root list and a range (`mv_at`, `mv_set`, `mv_slice`, `mv_view` in `YanCore.Eval`), so a write through it is a write of the root. E402 reads `mut_view` and a write through it as writes of the root, so no shared view of the root is in use across them, and names no root while a unique view of it, or anything that carries one, is still to be read, other than through it (`Fn.uniqueErrors`). A `View[T]` of items that hold no view may be a `let` parameter of a function of the module, and its result `from` such a parameter (`Ty.isPlainView`, #3868 item 1): E402 reads the call as a use of the view, and the result as borrowing what the argument does. The reader rejects any other list view as a parameter or a result, and a list view as a capture, a join point parameter or a `jump` argument, and a module that declares its own `View` or `MutView` keeps them (RFC 0173 D3). The loan table is in (#3562 step 3, RFC 0191 D5.2): `St.ver` gives each location a version, a write moves it past every entry's location's version (so it kills every entry it is the source of, `Ref.touch_kills`), an entry made at `k` gives `k` its source's version plus one, or keeps `k`'s own where that is higher, so no version goes down (#3701 item 1), and an entry is live while its source's version stays below its location's (`Ref.Live`). A std function on views, a direct call and a `ret` read only live entries, and `Inv.vlive` shows a clean module never meets a dead one. Step 4 restates T2's premise on it, starting with copies (#3134): a `let` or `var` of type `StrView` of a view shares the view's entry, so `Block.vsrcOk` follows it and its source may be written once both are read for the last time. A `var` of type `StrView` may then be reassigned a view of a variable (step 4b): `YanCore.Ref` records the new entry in place of the old (`Ref.repoint`), as a view `let` does, so the old source is kept only until the assignment and the new one from there (`Stmt.noWriteK`, `vassignOk`, `Stmt.vnext`; E402 in `yancore check` likewise, `Stmt.carriesNext`); any other assignment to it is a write. A view re-pointed at a slice of itself (`d = slice_clamped(let d, ..)`) keeps its source, or stays without an entry where it had none: `Ref.repoint` records no entry whose source is the variable it writes (#3701 item 3), so `Block.vsrcOk` asks nothing of that pair and a second such slice is clean too (`Inv.vnself`, #3701 item 6). An assignment whose right-hand side fails drops the old entry too (`Res.eraseView`). A `match` arm that binds the whole of the variable it matches to one name (step 4c, `Prog.armLet`) runs in `YanCore.Ref` as a view `let` of that variable followed by the arm's body (`Prog.armB`, `ExecStmt.matchLet`), so the binder shares the view's entry and the static rules read the arm as that block; such an arm no longer makes its function copy a view (`Stmt.copies`). A `let` that copies a view into a tuple whose only view item it is, or into `Some` of type `Option[StrView]` (`Ty.optView`), or takes either apart, copies the view's entry with it (`Ref.letEntry`, `Pat.unpackPairs`), and `YanCore.Ref` reads the holder's only string item through it (`Value.strItem`, a tuple's only string item or a variant's only string field, `Inv.vstr`, #3806 item 2). A `match` arm whose tuple pattern binds only items of the matched variable, one name or several, runs as such a `let` by the arm's pattern (`Prog.armLet`, `Pat.armTy`, `armStmt`), so where the tuple is a one-view tuple the binder of its view item takes the tuple's entry; an arm `Some { value: u }` runs the same way with type `Option[StrView]` (`Pat.armTy`), so `u` takes the entry of an `Option` a view was copied into; a tuple item of type `Option[StrView]` counts as its view item, so an `Option` copied into a tuple carries its entry there and a tuple pattern's item `Some { value: x }`, in a `let` or an arm, gives `x` the entry (`viewItems`, `bindsTy`, `Pat.armItem`, read through nested items by `Value.strs`, #3806 item 8); a match does not give the matched variable's type, so the static rules read each such binder as a view of the variable whatever its type (`Prog.armPairs`), as they read a binder of the whole. Every other copy of a view (a join point parameter, a tuple taken apart by a `match` arm that binds a name inside one of its items other than as `Some { value: x }`, a tuple with more than one view item, an `Option` built or taken apart otherwise, a record or another sum, a part assigned, a projection) stays the string it held, which is what a borrow reads while no source is written or moved while the copy is still to be read: E402's own rule (`Fn.borrowErrors`, which follows borrows through items, patterns, assignments to parts, jumps and loops). An assignment to a part of a variable gives the whole the part's borrows beside its own, for E402 (`Stmt.carry`) and E414 (`Fn.partBinds`), one set for the whole (RFC 0174 D6, #3562); for E402 one that writes every part that may carry a view, as one to the only view field of a record does, replaces them, as an assignment to the whole does (`Stmt.strong`, #3806 item 1). E402 gives a `match` arm binder the matched value's borrows only where its item may carry a view, by the matched variable's types (`Pat.viewNames`, `Stmt.strong`), and an arm on a borrowing name keeps the source only while its binders are still to be read (`Stmt.borrowLastArms`, #3814); where the reader knows the matched variable's tuple type, it takes an arm whose tuple pattern binds such an item, and names no nullary variant (`Scope.nul`, #3880), apart by a `let` of that type in a wildcard arm (`typedArm`), so the static rules and `YanCore.Ref` read each binder at its own type and an arm that writes the source before reading a non-view binder meets T2's premise (#3844). A loop body that leaves on every path and holds no `continue` of its loop runs once, so E402 reads it as a block (`Block.backEdge`, #3448). What a block carries to the names outside it drops what a statement carried to a variable the rest of the block reassigns whole before it can leave (`Block.kills`, #3853), as `Stmt.carriesNext` does in sequence, and what follows a whole reassignment reads only the new value (`Stmt.overwrites`, #3856); T2's premise likewise drops the copied entry where an `if`, a `match` or a `par` reassigns such a variable whole on every normal end of its branches (`Stmt.csum`, `CSum`), but still gives it the copied entry after a loop body (#3854). A `par` branch none of whose statements may `jump`, `break` or `continue` (`Block.mayJumpR`) cannot end the `par`, so a later branch's whole reassignment counts too (#3928). E402 follows a `jump`'s arguments into the join point's body, which may not write or move their sources while it still reads the parameter (`Block.jpBad`, `Stmt.jumpsKeep`). So a function copies a view (`Fn.copiesView`, step 4d) only where E402 fails or where it makes a copy E402 does not follow: a value of a call whose sources are unknown (`Rhs.opaque`), whole or assigned to a part of a variable, an `inout` argument to a call that is not of a function of the module (`Call.known`; for one that is, E402 follows what the callee stores, `Rhs.inoutCarry`, #3134), a `break` value, or a closure passed on in an `assert`, a `become` or a call that is not `Call.followsClos`. A closure passed on to a function of the module that fails with nothing that may carry a view copies nothing E402 does not follow: E402 carries its captures to the call's result and to its `inout` arguments that may carry a view, by the callee's signature (`Rhs.carried`, `Rhs.inoutCarry`, #3562), so a function that passes such a closure to a callee that keeps it and writes the captured view's source after the closure's last use meets T2's premise. Making a closure copies nothing:
each call of it in the function that makes it passes the captures themselves. `YanCore.Ref` passes a variable that may hold a view to an `inout` parameter of view type that may too (`Param.viewIn`) by copy-in, copy-out: the parameter takes the variable's entry, and when the call ends normally or fails the variable takes the parameter's final value, and takes its entry only when that entry's source is one of the call's view sources other than the variable itself; otherwise it holds a copy with no entry (`Ref.copies`, `Ref.copyEnd`, `Ref.copyOut`, #3134). `Call.clean` lets a direct call write a variable that may hold a view only by copy (`Call.copyKeys`), and pass such a parameter only such a variable (`Call.clean_viewIn`). `Fn.viewsClean` admits an `inout` parameter that may hold a view only when it is such a parameter (`Fn.clean_inoutMv`), which the function may re-point as it may a `var` view it makes. The reader gives each `inout` parameter of type `StrView` of a declared function the function's name (`paramName`, `x%f`), as it does a `var` view, so `Prog.mv` marks it (`Fn.viewParam`) without marking a variable of another function. The rules for views within a frame already read a direct call that passes a variable by copy as a re-point of that variable from the call's view arguments (`Rhs.copyPairs` in `Stmt.vlets`, `Stmt.rpk` and `Stmt.noWriteK`), and `YanCore.RefViews` bounds what such a call does to its caller's view table (`vs_callFn_fn`). T2 simulates the caller's side of such a direct call: its targets leave the copied variables out (`targets_ptr`, over `Call.copyKeys`), a copied parameter's entry is a call entry (`VEntOk`), and the copy-out keeps the caller's frame related (`call_simC`). A `let` or an assignment reads its right-hand side as re-pointing only the variables it copies (`rhs_fstep`, `Kept.freeRhs`); `Stmt.clean` asks that it bind or write none of them, nor a variable whose entry it copies (`Rhs.copyFresh`). `Fn.viewsClean` asks of such a parameter that the function keep it but for re-pointing it (`Fn.keepsV`), and the callee's frame reads it as a view from the entry (`enter_mark`). A contract passes nothing by copy (`Rhs.noCopy` in `Fn.clean`), so checking one changes no entry (`views_checkAll_vcall`). `YanCore.Sem` passes such a parameter by copy through a closure too, and a `become` hands back the final value of the parameter in its position, so `YanCore.Ref` does the same: a call through a closure passes it by copy and hands it back to the location it would have passed, the argument's, the by-reference capture's or the new frame's, before the closure takes its captures (`viewMask`, `viewCopies`, `copyBackEnd`), and a `become` hands back, as a copy, the final value of the parameter in its position to the frame's own location of each `inout` parameter that got no location of the caller's (`passEnd`, `becomeCopies`). T2 simulates both: once the closure call's copies are made, the run ends as one that passed every location (`copyBack_rel`), so the caller's side is the one for pointers (`clos_sim`); a `become` writes only locations of the frame's own, and what it hands back there is what `YanCore.Sem` hands back (`become_end`, over `COuts` at every `inout` parameter with no location). A `become` passes such a parameter only a parameter of the frame that may hold a view too (`Call.clean_viewIn`, kept in `BecOk`), which the frame got no location for, so the function it becomes gets none there either (`bec_noView`). Such a `become` writes the parameter only by that copy, which drops its entry, so `Stmt.noWriteK` reads it as a re-point of the parameter, as it reads a direct call that passes it by copy, and `Fn.keepsV` admits a function that passes its own parameter on that way (`inout_view_passed_through_become`). A `become` also leaves a variable it passes `let` to a `let` parameter of view type (`Call.becLets`): the function it becomes gets the value only, with no entry, so `Stmt.noWriteK` reads the `become` as leaving it, and `Fn.viewsClean` asks of a `let` parameter of view type only that the function keep it as `Fn.keepsV` reads it, which is all the callee's frame needs of it (`enter_mark`). So a function may pass such a parameter on through a `become` (`let_view_passed_through_become`, `let_view_become_show`). T2 no longer reads the frame's freedom from pointer entries at the `become` off `Kept`, whose one predicate covers view and pointer entries alike: a `become` signal comes only from code that holds a `become` (`Bec`, the condition each motive's `BecOk` now carries), a body that holds one keeps no parameter (`Fn.keeps`), and a call records a pointer entry only at a parameter the function keeps, so the frame has none (`Frame.noEntBec`), which `become_end` needs; the `become` writes every other variable. No step of T2 relies on a clean function having no such parameter, so T2 covers a direct call that passes a view `inout` by copy: two probes that do so meet its premise (`inout_store_other_source_written`, `inout_view_passed_between`), and Sem and the `yan` backends agree on both. A view returned `from` such a parameter is read as a view of the caller's variable (`Rhs.viewSrcs`), though `YanCore.Ref` gives it the source of that variable's entry and never the variable itself (`viewArgEnt`, `retEntry`), as it gives a view copy (`letEntry`). So naming the caller's variable would miss the premise once that variable is re-pointed while the view is in use (`inout_view_from_repointed`). `Stmt.vlets` keeps such a pair, but `Block.vsrcOk` asks only of the sources a statement makes (`Stmt.vmade`, #3134): a pair whose new entry `YanCore.Ref` always copies from the variable's own entry only carries a borrow. Such a pair is a view copy (`letEntry`), an arm binder (`Prog.armLet`, of which `Stmt.vsrcOkArms` now asks nothing), and a variable passed to a `let` parameter of view type or by copy (`viewArgEnt`, which `fromSrcs` and `copyOut` read); `std.text.view`, `slice_clamped` and a `from` parameter of type `Str` (`Fn.strVars`) may make one at the variable itself (`viewOf`), and give the made sources (`Rhs.madeSrcs`, and `Rhs.copyMade` for the variables a call copies). `VNew` takes the made sources and lets a new entry's source be one of them or the source of an entry already at a source of the step (`FStepM`; `FStep` is its case where every source counts as made), and `VKept.stepM` and `QSeq.tail` read the step through it, so T2 and T2Back stand. So `inout_view_from_repointed` meets the premise. `Block.vsrcOk` reads views and sources in the order a text runs (`Stmt.vsum`, #3134): `made` pairs a view with a source at which the run may make its entry, and `copy` pairs a view with a variable whose earlier entry the run may copy to it. A block composes its statements (`VSum.seq`: an entry a later statement copies may be one an earlier one made or copied), an `if` or `match` joins its blocks, and a loop whose body runs once is its body. A body runs once when its last statement leaves (`break`, `ret`, `fail`, `unreachable`) and nothing in it continues the loop (`Block.once`, `once_again`); unlike E402's `Block.backEdge` it does not read a `jump` as leaving, since a join point's body that ends normally goes on after the `jump`. Such a body needs no `Block.loopOk` (`Block.loopOkL`). The view motives of the run prove the relational step (`VNewR`, `FStepR`) against the summary, and `VKept.stmtR` reads it, with `vsum_ren_stmt` for the renamed text. So a copy and then a re-point in a block, an `if` or `match` block, or a body that runs once meet the premise (`loop_body_never_ends`, `if_copy_then_repoint`), and the copy still borrows the old source (`if_copy_then_repoint_old_source_written` misses it). A simple statement, a `par`, a loop that may run again and a block whose join points make views still cross every view they make with every source they make (`VSum.prod`). A `par` branch still asks of every source its views name (`Stmt.vsrcOkBranches`). A new view is checked from its sources, not from the variable that holds it (`Block.vsrcOk`). The second step is the pointer reading, in three parts. The first is in: in `YanCore.Ref`
`St.views` maps a view's location to its source's location and a char range. `let x =
std.text.view(let t)` records x's entry, `slice_clamped` of a view composes its entry, and
`of_view`, `char_count` and `slice_clamped` read a view argument through the table, at the source's
current value. `Fn.viewsClean` keeps a view and its source bound once, never written after the view
is made (no assignment, `inout` or capture by reference, no rebinding by a pattern, join point or
`become`), with no view named by a parameter. A join point body makes views only of the
variables it binds, and keeps their sources to its end, as if each were read after it
(`Block.jpOk`, #3806 item 6): `YanCore.Ref` takes their entries off when the body ends normally or
jumps, as a loop's back edge does (`Ref.RunJp`), so the code after the `jump` sees each entry it
had or none (`DropsOnly`, `jpDrop_views`), and `Block.vsrcOk` checks the body with any later code
once it checks it with its own views still to be read (`vsrcOk_jp`). A loop body
may make views only by re-pointing a `var` of type `StrView` it writes no other way, while it
writes and moves nothing they view (`Block.loopOk`, #3701 item 2): each run of the body then
starts with the views the last one made, whose sources it keeps (`VKept.loopIter`). A `par`
branch is checked as a block with the later branches still to run; a view it makes is written by no
later branch but by a re-point (`Stmt.parKeys`), and one still to be read after the branch keeps
its source through the later branches (`Stmt.vsrcOkBranches`, `VKept.parIter`, #3701 item 2).
T2 and `t2_equiv` hold on modules that pass it: `Inv.vsync` says each entry's location holds the
slice of its source's current value. The second part, views across calls, is in two steps (#3027).
The first is in (#3031): a direct call that passes a view to a `let` parameter of type `StrView`
records the view's entry at the parameter, so the callee reads the caller's source through the
table; the callee keeps such a parameter (`Fn.viewsClean`), and `Inv.vsrc` admits a source in an
older frame that the callee's variables cannot reach. The second is in (#3032): views returned
through `from`. A `let` parameter of type `Str` that the `from` clause names borrows the caller's
string the same way, so a view the callee makes of it has the caller's source; the callee keeps
every parameter it borrows (`Fn.borrows`), and `let x = g(...)` of a function that returns a view
counts as a view of the variables at `g`'s `from` positions (`Rhs.viewSrcs`). `ret` hands back the
returned view's entry with its value (`St.rview`), a direct call keeps it only when a `from`
parameter borrows its source (`retEntry`), and the caller's `let` records it at `x` (`callEntry`).
T2 shows the entry handed back is in sync: the returned variable holds the value (`RetIn`, from
`YanCore.RefRet`), its source is the caller's, which the `ensures` clauses cannot write
(`retSync_ret`), so `x` holds the slice of the source's current value (`entry_facts`, `let_sim`). The third
part is the caller's borrow (#3028, 4.5 with exclusivity, 4.3), in two steps. The first is in
(#3042): a view borrows its sources until its last use, so no source is written, passed `inout`
or `sink`, moved or rebound while the view, a view made from it or a copy of it is still to be
read, and after that it may be (`Block.borrowKeeps`). A join point's body runs at each `jump` to
it, so the variables it reads are still to be read at every statement of its block (#3075); its
declaration runs nothing. At a `jump`, the body may write or move a source only after its last
read of a parameter a view of it is passed to, and not at all where it reads the view as a free
name or where the view, or a copy the body makes of it, is read after the run resumes past the
statement that holds the `jump` (`Stmt.jumpsKeep`, #3134). E402 reads a `par`'s branches in order, as
it runs them: a later branch, and a `jump` in it, sees what an earlier branch carried to an outer
name (`Stmt.carryBranches`, `Stmt.jumpsKeepBranches`, #3849). T2's premise checks the join points at each
statement that may `jump` (`Block.jkeeps`): none may touch the source while a view the statement
leaves is still to be read after it, by the bodies or after the run; a `let`, an assignment, an
`assert` or a statement of a right-hand side never ends with a `jump` (`YanCore.NoJump`), and a
join point's declaration runs nothing (`Stmt.declKeepsSrc`, #3846). The source of `let x = g(...)`, where `g`
returns a view, is what the call passes at `g`'s `from` positions. `yancore check` reports a break
as E402 (`Module.borrowOk`), and `drt.py cases` checks it on probes that write a source before
and after its view's last use; `yan check` reports the same breaks on Yan Core text (#3044), and
`yancore run`, like `yan run`, checks the view rules and the borrow before it runs. A block that never writes or moves a source keeps every borrow of
it, unless it jumps with one to a join point whose body does, so `Module.clean`, which writes no
source once a view of it is made, is the strict case. The second step (#3043) relaxes `Module.clean` to the borrow and proves T2 for
it: once a source is written, the entries of its dead views are out of sync. It is in two parts.
The first indexes the invariant by the variables still to be read: each case of the simulation
takes `later`, the variables read after it (a loop body's own, the join points', `ensures`), and
relates the states on entry for the code's variables and `later`, and on exit for `later`.
`Inv.vsync` holds only for those, `Inv.vstr` keeps every view a string, and `Inv.vfor` keeps an
entry whose source is a location of an older frame in sync whatever is read, since no write of
the frame reaches it. T2 holds unchanged on `Module.clean`. The second (#3074) relaxes
`Module.clean`: a view's source is kept unwritten only while the view, or a view made from it, is
still to be read (`Block.vsrcOk`, with `Stmt.vkeep` reading "still to be read" as for the borrow),
and may be written after that last read. The reference semantics reads a copy of a view as the
string it held, so the check does not follow copies, and a function that may copy a view keeps the
earlier rule (`Fn.copiesView`, #3133). `Kept` now asks only that a view's entry or a pointer
names a variable of `later`, and `VKept` that a source stays unwritten while a view of it is in
`later`, so the entry of a view out of `later` may go out of sync. `t2` and `t2_equiv` hold on the
relaxed rule with their statements unchanged, and `Module.clean_of_strict` shows it accepts every
module the old rule (`Module.cleanStrict`) did. Both rules keep a source from a `sink` or `move`
while a view of it is in use, as E402 does (`Stmt.keepsSrc`, #3128): the reference semantics does
not end a location at a move, but 4.5 does. `yancore clean` runs the check, and `drt.py cases`
checks that the probes that write a source after its view's last use meet it and that
`sink_while_in_use` does not. E402 still accepts modules the relaxed rule rejects (#3129). A loop
body's views are covered: `YanCore.Ref` drops the entries of the views a body binds at its back
edge, where their scope ends, and the body re-points any other view only where it keeps the
source (#3035, #3701 item 2); every accepted loop probe meets the rule, and so does every accepted
`par` probe but one, where a branch jumps out and the reader leaves a later `let` of a branch's
name unrenamed. Then phases 3 and 4 add T3 to T5 of the study. A proof with `sorry` never merges.
