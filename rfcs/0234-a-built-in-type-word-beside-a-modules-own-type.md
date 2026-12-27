# 0234: A built-in type word beside a module's own type of its name

- Status: accepted (2026-12-27, under standing acceptance #2437); issues #4447, #4450
- Research: no study (no Claude Doc). The evidence is below: runs on the #4438 fix (15e7ecac,
  `yan check`, `yan run` on the interpreter and Cranelift, `yan view`), the spec rows on type
  names (R1274, R1417, R1498, R1500, decision #4440), the Yan Core grammar (3.5), and the std
  sources that document each built-in.
- Rows: R1565 (D1), R1566 (D2), R1567 (D3), R1568 (D4), with their conformance cases in the
  same PR (case with row, #1025).

## Summary

A module may declare its own `record Str`, `CStr` or `Unit` (R1274, decision #4440), and a bare
type name written in it is then its own type. Yan Core has no other spelling for the built-in,
so a value of the built-in and a value of the module's type print alike, and `Cx::fits`, which
compares type texts, takes either for the other. `yan check` accepts a std result `Str` at the
module's `Str`, the module's `Str` at a std parameter, `"x"` at the module's `CStr` and `()` at
the module's `Unit`; Cranelift then reads the string's memory as the record, panics, or stops
(#4447). Elaboration writes the built-in `Unit` and `CStr` by their bare names beside a Yan Agent
`class Unit` or `class CStr`, so `yan view` gives the module's own `Unit` return type back as
`None` and drops the `c` of a C string literal (#4450). This RFC spells each of the three built-ins
by its full path beside a module's own type of its name, `std.text.Str`, `std.ffi.CStr` and
`std.prelude.Unit`, as R1498 already spells `std.time.TimeZone` (D1); elaboration and `yan view`
write it so (D2); the view back writes `str`, `None` and `c"..."` (D3); and every engine lays the
full path out as the built-in and the module's own type as its record (D4).

## Evidence

- **What the base does.** On the #4438 fix, 2026-12-27 (native is Cranelift):

  | Program | check | interpreter | native | this RFC |
  | --- | --- | --- | --- | --- |
  | `let w: Str = std.text.concat(..)` beside `record Str`, then `w.n` | accepted | stops: field of `Str("ab")` | exits 0, reads `w.n` out of the string | E201 at the call |
  | `std.io.print(cap io, let s)`, `s` the module's `Str` | accepted | stops: no `print` of a record | E017 aggregate operand | E201 at `s` |
  | `ret "x"` at `-> CStr` beside `record CStr` | accepted | stops: field of `Str("x")` | `panic(assert)` reading the string as the record | E201 at the literal |
  | `ret ()` at `-> Unit` beside `record Unit` | accepted | stops: field of `Unit` | E017 field `n` | E201 at the literal |
  | Yan Agent `class Unit` with `f() -> Unit` and `print(f().n)` | accepted | `1` | E017 field `n`: the record laid out as the unit | `1` on every engine |
  | Yan Agent `class CStr` with `s = c"abc"` | accepted | `ok` | `ok` | `ok` |
  | `yan view --as yir`, then `--as yag`, of the `class Unit` program | | `def f():`, which then fails E201 and E203 | | `def f() -> Unit:`, which prints `1` |
  | the same of `s = c"abc"`, with or without a `class CStr` | | `s = "abc"`, a `str` | | `s = c"abc"` |
  | `let w: std.text.Str = std.text.concat(..)` beside `record Str` | E201 "expected `std.text.Str`, found Str" | | | accepted; prints `ab` on every engine |

- **No spelling exists.** The Yan Core grammar (3.5) has `"Str"` and `"Unit"` among its type
  words, and `CStr` is a path of `core.ffi` (12.1). No spec, RFC or study names any of the three
  by a qualified path. A module-qualified own type (`qual.Unit` in `module qual`) is E201 against
  `Unit { n: 1 }`, so there is no spelling for the module's side either. Under R1274 the bare
  name is the module's own type, and R1417 already keeps a Yan Core `record StrView` an
  ordinary type.
- **The existing mechanism.** R1498 holds "a std type the module also declares by name as
  `std.<module>.<name>`", and #4189 applied it to the built-in std types laid out with no
  declaration of the program (`std_copy::BUILT_IN`: the time types, `Command`, `Secret`): the
  elaborator spells them so where the module declares a type of the name
  (`stdlib::built_in::spelled`), a std signature is spelled so in the module
  (`std_copy::in_module`, read by the checker through `std_call::params_in` and `result_in`),
  and the native layout reads the path as the built-in (`shape.rs`). Each entry names the std
  module whose source documents it (`time.yag`: "Exact time: `Duration`, `Instant`, ...").
- **An internal-only marker does not work.** Yan Core text is the whole program (3.5). The
  printed Yan Core of the valid `class Unit` program writes `fn main(..) -> Unit { .. ret () }`
  beside `record Unit`, which R1274 reads as `()` at the module's own `Unit`. A checker that
  refuses item 4 would refuse that printed text, while a mark never printed would make one
  text mean two programs.
- **Which std module.**
  - `Str`: `std.text` (`alloc/text.yag`, "Methods on str and char"; `std.text.concat` returns
    the `Str` of item 1).
  - `CStr`: `std.ffi` (12.1: "`core.ffi` provides ... `CStr`"; `core/ffi.yag`, "The
    foreign-function types beyond the C scalars, which are built in"). A core-tier module is
    spelled `std.<module>` as every std module is (R562, `std.math.Round`).
  - `Unit`: no std source documents it. It is a Yan Core type word (3.5) laid out with the
    scalars (R1233), and the surfaces' `None` result needs no import in any module. The options
    are in D1.

## Decisions

### D1: the full path of a built-in type word beside a module's own type of its name

In a module that declares a record, sum or newtype named `Str`, `CStr` or `Unit`, the bare name is
the module's own type (R1274), and Yan Core spells the built-in by its full path,
`std.<module>.<name>`, as R1498 spells a built-in std type: `std.text.Str`, `std.ffi.CStr` and
`std.prelude.Unit`. Everywhere else the bare name is the built-in. The full path is one segment
where a type name stands, as `std.time.TimeZone` is (#4200), and names the built-in in every
module.

This spelling covers every place a value of the built-in comes from:

- a std item's signature, written in std (R1498);
- the string and unit literals, so `"x"` has type `std.text.Str` (or `std.ffi.CStr` where one
  is declared) and `()` has type `std.prelude.Unit` in such a module.

A value of the built-in never fits the module's own type, nor its value the built-in: E201,
where the literal case names the literal. A statement that discards a result of the built-in
`Unit`, `std.prelude.Unit` in such a module, discards no value. A result of the module's own
`Unit` is a value, and discarding it is E312.

Options weighed:

- (A) Extend R1498's `std.<module>.<name>` to the three type words, through the one table
  `std_copy::BUILT_IN` and the one spelling function every pass already reads. The checker then
  tells the built-in and the module's type apart by their text, with no list of its own, and
  #4438's `Written` marker and `HIDDEN` list become redundant and are removed (law 12). Chosen.
- (B) A Yan Core root of its own for the type words, such as `core.Str`. It is a second scheme
  beside `std.<module>.<name>`. Rejected.
- (C) Rename the module's own type in elaborated Yan Core. It contradicts R1274 and decision
  #4440 for Yan Core and R1417, and changes the name a record shows. Rejected.
- (D) Refuse a declaration named `Str`, `CStr` or `Unit`. Decision #4440 and RFC 0146 D1 chose
  that a module's own type wins, and both Yan Agent programs above run today. Rejected.
- (E) A mark inside the compiler that is never printed. Rejected, as the evidence shows.

The std module of `Unit`:

- (a) `std.prelude.Unit`. The prelude is the std module of the names in scope in every module
  without an import (17.2, `prelude.yag`), and the built-in `Unit` is such a name: Yan Agent's
  and Yan's `None` result needs no import anywhere. A reader of printed Yan Core sees the unit
  that is always there. Chosen. The prelude's source sits in the `alloc` tier while `Unit` needs
  nothing. A spelling imports nothing, and R562's tier rule is about imports.
- (b) `std.result.Unit`. `result.yag` documents `Result`, `Option` and `Exit`, and naming the
  unit there suggests it is one of them. Rejected.
- (c) `std.core.Unit`. `core` is a tier, a directory (17.1, R562), not a module. It would be the
  only std path that names no module. Rejected.
- (d) `std.mem.Unit`. `mem.yag` documents layout queries, which every type answers. Rejected.
- (e) A spelling of its own, such as `None` or `Tuple()`. `None` is `Option`'s variant in Yan
  Core text (R476), and `Tuple(..)` takes one type or more. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: R1565

### D2: elaboration and `yan view` spell the built-in by its full path

Elaboration writes the built-in `Str`, `CStr` (the type of `c"..."`) and `Unit` (Yan Agent's and
Yan's `None` result) by their full paths in a module that declares a type of the name, and by
their bare names in every other module, so no program that declares none changes. So `yan view
--as yir` of a Yan Agent `class Unit` program prints `fn main(cap io: Io) -> std.prelude.Unit`
beside `fn f() -> Unit`, and of a `class CStr` program `let s: std.ffi.CStr = "abc"`.

In a Yan Agent ffi module, a `class CStr` likewise hides the built-in `CStr`, which the module
names `ffi.CStr` there, as a module names `time.TimeZone` beside its own (R1274). Before, the
ffi type took the bare name whatever the module declared.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: R1566

### D3: the view back writes the surfaces' own spelling of the built-in

Raise reads a bare `Str`, `CStr` or `Unit` as the module's own type where the module declares a
type of the name, and as the built-in elsewhere. It writes the built-in as the surfaces do:

- the built-in `Unit` as `None` (a function returning it has no written result type);
- `std.text.Str` as `str`;
- a string literal bound at the built-in `CStr` as a C string literal, `c"..."`, whether or not
  the module declares a `CStr`, since Yan Core has one string literal (#2823);
- `std.ffi.CStr` elsewhere through its std module, `ffi.CStr`, as `std_copy::written` names
  every built-in std type.

So the view of the `class Unit` program writes `def f() -> Unit:` and runs, and `s = c"abc"`
comes back with its prefix.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: R1567

### D4: every engine lays the full path out as the built-in

The interpreter, Cranelift, the machine backend and `--ub` lay out `std.text.Str`,
`std.ffi.CStr` and `std.prelude.Unit` as the built-in of the name, and a module's own `Str`,
`CStr` or `Unit` as the record or sum it declares. A module's own `record Unit` was laid out as
the unit by Cranelift, and is a record now.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: R1568

## Out of scope

- Yan Agent `class Str` stays E200 (#4204). Yan Agent's `str` and a class named `Str` share the
  HIR name `Str` (16.3), so elaboration cannot tell them apart before HIR does. D1 gives the
  spelling Yan Core will hold once it can, `std.text.Str` beside `record Str`.
- The scalar words (`i64`, `bool`, `char` and the rest) as record names are #4205.

## Spec changes

- 17.2, after "Std signatures resolve in std (R1498)": D1, D2 and D4 (R1565, R1566, R1568;
  R1565 amends R1498).
- 3.5, the rules on the grammar: D1, the full paths of the type words (R1565).
- 16.5, after "Arrays through Yan Core": D3 (R1567).
