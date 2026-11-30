# 0103: Field visibility and reflected field access

- Status: accepted
- Research: none; source reading at main 2d20402 (2026-11-29) of `crates/yan-elab/src/package.rs`
  (`check_visible`), `crates/yan-interp/src/meta.rs` (`declared`), `crates/yan-yn/src/lower.rs`
  (`ExprKind::Reflect`), against 3.5 (R1069, R1134), 10.4 and `std.meta` in 17 (R939, R941), RFC 0051 D2 and RFC 0084 D3.
  Issue #1968; blocks E264 in #1957; parent #825 item 1.
- Rows: D1 R1151, R1152 (stage 1a), R1159 to R1164 (stage 1b); D3 R1168, D4 R1169, D5 R1170 (stage 2); D6 R1171, R1172 (stage 3)

## Summary

10.4 and `std.meta` (17) say reflection is access-checked at the call site: `info(T)` leaves out a field the call site
cannot see and `x.(f)` on it is E264. Neither half can be implemented, because "a field the call site can see"
is not defined. The grammar accepts a modifier on a field (3.5 `Field ::= [Vis] Name ":" Type`), but R1069
speaks of items only, no pass checks a field access against it, and no source file in the repository writes one
(main 2d20402). This RFC defines field visibility (D1, D2), then defines the call site of a reflection request
(D3), what `info` filters and reports (D4, D5), and the meaning of `x.(f)` (D6). It adds no reflection power: every
item narrows what a module can reach to what it could already write by hand.

The recommended set is the most correct long-term design and is not the cheapest: D1 turns on a check that
existing multi-module programs do not pass until their shared fields are marked.

## Decisions

### D1: a field is private, `pkg` or `pub`, by the item rule

R1069 applies to record fields unchanged. A field with no modifier is named only in the module that declares
its record, a `pkg` field in every module of that package, a `pub` field also by dependents. A field's
visibility is capped by its record's: a `pub` field of a `pkg` record is reachable where the record is.

Naming a field means any of: a read `x.f`, an assignment or `&x.f`, a field in a record literal, in a `with`
update or in a pattern. Consequences that follow, stated so they are rows and cases, not surprises:

1. A record literal needs every field of the record visible at the site, including a field with a default.
   A module that hides a field offers a function to build the record.
2. A pattern on a record with a field not visible at the site needs `..`, as for `@non_exhaustive` (10.6).
3. Access is by module, never by type: an `impl` for `T` written in another module gets no access to the
   private fields of `T`.
4. A field of a sum variant takes the visibility of its sum, as the variant does (R1069); a modifier on a
   variant field is not accepted. A newtype's `value` takes the visibility of the newtype. Tuples have no
   field visibility.
5. A field that is not `pub` is outside the exported API (20.6), so adding, removing or retyping one is not a
   breaking change, and R1134 binds only the `pub` fields of a `pub` record.

Naming a field that is not visible is a new code in the E2 family, next to E203, whose message proposes `pkg`
and `pub` as E287's does.

Options weighed:

1. The item rule, private by default (recommended). One visibility rule for items and fields, and one
   predicate in the toolchain (D2). A record can hold an invariant, because code outside its module cannot
   write its fields. Unmarked fields leave the exported API, so private representation can change without
   a major bump. It agrees with what `FieldInfo.public` already reports (`f.vis.is_pub()`). Cost: every field
   read across a module boundary today needs `pkg` or `pub`; no source in the repository has a field
   modifier, so the migration touches every multi-module program, std included. Size is not yet measured
   (stage 1 measures it before the check becomes an error).
2. A field with no modifier takes the visibility of its record. No migration and less to write in Yan
   Agent. But a private field in a `pub` record cannot be written without a new narrowing keyword (names are
   frozen), unmarked means two different things for an item and for a field, and every field of a `pub`
   record stays in the exported API forever.
3. Fields have no visibility; a field is reachable wherever its type is. The modifier in the grammar and
   `FieldInfo.public` become dead and are removed, the "left out" sentence of `std.meta` is deleted, and E264
   remains only as an item check. Cheapest, and it gives up encapsulation for good: adding it after 0.1.0 is
   a breaking change for every package.

- Decision: accepted, option 1 (Antonio, "Accept all", cmsg_014jqsmRQfVdtFkGwF8cBScEKnJ1kVawqpBdckf1bm5HyV, 2026-11-29)
- Row: R1151, R1152, R1159 to R1164; code E290
- Amended 2026-11-29 (#2026, Antonio, card cmsg_014jqsmRQfVdtFkGwF8cBScEMUEgGNczy9x2nf9TpHCk8S, "Make it a major change"): consequence 5 has one exception. Adding the first field that is not `pub` to a `pub` record whose fields were all `pub` is a major change, because consequence 1 takes the record's literal away from dependents. Row: R1165

### D2: one visibility predicate

Item paths (E287), field naming (D1), the `info` filter (D4) and `x.(f)` (D6) ask one question, "is a thing
declared with visibility `v` in module `m` of package `p` visible from module `m2` of package `p2`", and it is
computed in one place. `check_visible` in `yan-elab` is that place today for items; fields and reflection call
the same function, extended, not a copy (development law: one fact, one representation). This item is a
constraint on the implementation and takes no spec row of its own.

- Decision: accepted (Antonio, "Accept all", cmsg_014jqsmRQfVdtFkGwF8cBScEKnJ1kVawqpBdckf1bm5HyV, 2026-11-29)
- Row: none

### D3: the access module of a reflection request is where it is written

Every `info(...)` call and every `x.(f)` has an access module, and "the call site" in 10.4 and `std.meta` (17) means that
module:

1. It is the module whose source contains the expression. A stage-0 function or type function defined in
   module `a` and applied from module `b` reflects with the access of `a`.
2. In a `derived` body it is the module of the type that carries `@derive`, which 10.4 already states ("with
   the defining module's access"). Writing `@derive(Tr)` on a declaration is the grant.
3. Items returned by an `@attribute` function are checked as if written in the module of the annotated
   declaration. An `info(...)` call inside the attribute function's own body follows rule 1. `DeclInfo`
   carries no field data, so nothing in it is filtered; its shape belongs to RFC 0104 (#1969).
4. A type reified by `record_type`, `sum_type` or `newtype` is declared, for visibility, in the module that
   contains the reifier call, not in the module that applies the type function.

Reflection values are ordinary stage-0 data and may be passed anywhere: a module that can see a field may hand
its `FieldInfo` to a library. What does not travel is access: the library still cannot write `x.(f)` on it
(D6). Code that must read private fields of another module's type is generated into that module, through rule
2 or 3.

Options weighed:

1. Where written (recommended). The result of a type function depends only on the function and its
   arguments, so the identity (function, stage-0 argument hash) and its memo (10.4, R143) stay sound. It
   matches the hygiene rule that names in `derived` bodies and attribute functions resolve where they are
   written. A generic library sees only what it could name by hand, which is the meaning of "never widens
   access".
2. Where the enclosing type function or stage-0 function is applied. A serializer in another package then
   sees its caller's private fields with no `@derive`. But `f(T)` applied in two modules would return two
   different results under one identity, so the memo key would need the caller, and type identity would
   depend on who asked. Any callee could also read its caller's private fields without the caller saying so.
3. An explicit access value passed to `info` (the C++26 `access_context` shape). Most flexible; adds a new
   stage-0 type and a forgeable-token question for something rules 2 and 3 already cover. Can be added
   later without breaking option 1.

- Decision: accepted, option 1 (Antonio, "Accept all", cmsg_014jqsmRQfVdtFkGwF8cBScEKnJ1kVawqpBdckf1bm5HyV, 2026-11-29)
- Row: R1168

### D4: what `info` leaves out, and that it says so

`info(T)` for a record lists the fields visible from the access module, in declaration order. It never fails
on visibility. `info(module)` lists the items visible from the access module, by R1069. A `Type` handle
reached through reflection for a type the access module cannot name is still a valid handle: `info` on it
reports its name, parameters and layout and whatever fields are visible, normally none.

`RecordInfo` gains `hidden: int`, the number of fields left out. Without it the read, transform, reify idiom
of RFC 0051 D3 silently builds a type that lacks the hidden fields, and a hand-written serializer silently
drops data; with it the library can `compile_error`. `layout` already shows that hidden fields exist, so the
count reveals nothing new. `record_type` ignores `hidden`, as it ignores `layout`.

Options weighed:

1. Filter and report the count (recommended).
2. Filter silently (`std.meta` as written). A partial list cannot be told from a complete one; contradicts fail
   loud.
3. `info` fails with E264 when any field is hidden. A generic walk over `info(T).fields[i].ty` then fails
   on the first type with a private field, and a library cannot handle the case itself.

- Decision: accepted, option 1 (Antonio, "Accept all", cmsg_014jqsmRQfVdtFkGwF8cBScEKnJ1kVawqpBdckf1bm5HyV, 2026-11-29)
- Row: R1169

### D5: `FieldInfo` reports the three levels

`FieldInfo.public: bool` is replaced by `vis: Vis`, where `Vis` is the `std.meta` sum `Private() | Pkg() |
Pub()`. With `pkg` fields a `bool` loses a level: a module reading its own package's record sees a `pkg`
field as `public: false`, and `record_type` over it declares the field private (`meta.rs` maps `false` to
private today). `public` is an accepted name (R939), so this item is also the rename request the frozen-name
rule asks for.

Options weighed:

1. Replace `public` with `vis` (recommended). One representation of the fact, lossless round trip through
   the reifiers. Breaks stage-0 code that reads `public`; the repository's own uses are in `std.meta` cases.
2. Keep `public: bool`. No rename. A `pkg` field cannot be told from a private one and reifies as private.
3. Keep `public` and add `vis`. Two representations of one fact.

- Decision: accepted, option 1 (Antonio, "Accept all", cmsg_014jqsmRQfVdtFkGwF8cBScEKnJ1kVawqpBdckf1bm5HyV, 2026-11-29)
- Row: R1170

### D6: `x.(f)` is a field place named at stage 0

In `x.(f)`, `f` is a stage-0 expression of type `FieldInfo`; a value not known at stage 0 is rejected at the site (existing stage-0 code or a new one, settled in stage 3). Elaboration
evaluates `f`, takes its `name`, and rewrites the expression to the ordinary field place `x.name`, before
type and ownership checking. Everything after the rewrite is the ordinary field path: it is a read, an
assignment target or a borrow under the rules of `x.name`, its type is the declared type of that field in the
type of `x` (not `f.ty`), and moves and spans are those of the written `x.(f)`.

1. The type of `x` has no field of that name: E203 at `x.(f)`.
2. The field is not visible from the access module (D3): E264 at `x.(f)`. This is the D1 check on the
   rewritten place, reported as E264 because the name came from reflection; in a generic or stage-0 context
   the message carries the stage-0 backtrace, as E270 does.
3. Only `name` is read. A `FieldInfo` built by hand is a name and nothing more, so one cannot be forged into
   access.

E264 is reported only here. Its catalogue text keeps "item or field": the item half is realized by the
`info(module)` filter of D4, and no reflective item access form exists to report it on.

Options weighed:

1. Rewrite to the ordinary place (recommended). No second representation of field access in any later
   pass, interpreter and native agree by construction, and E264 cannot disagree with the D1 check.
2. A distinct reflected-access node carried through HIR and MIR. A second ownership and span path for one
   operation.
3. `f` is a `str`. Loses the link to `info`, and invites run-time names, which 10.4 excludes.
4. `FieldInfo` as an unforgeable token whose possession grants access. `FieldInfo` is a plain record that
   reifiers take from user code (RFC 0051 D3), so it would need a second, opaque type, and access would then
   widen to whoever is handed one.

- Decision: accepted, option 1 (Antonio, "Accept all", cmsg_014jqsmRQfVdtFkGwF8cBScEKnJ1kVawqpBdckf1bm5HyV, 2026-11-29)
- Row: R1171, R1172; code E291 for an `f` not known at stage 0 (stage 3, #2018)

## Stages

Each stage is one PR set with its conformance cases; rows and codes are numbered in the writing PR.

1. D1, D2: the predicate, the field check and its code. First as a census (count of failing sites in std,
   `examples/`, `selfhost/` and `conformance/`, reported on #1968), then the migration of those sources,
   then the error. Existing cases that break are edited in a lead-owned PR.
2. D3, D4, D5: `info` takes its access module; `hidden`; `vis`.
3. D6: lower `x.(f)` in Yan (Yan Core has no spelling of it: elaboration rewrites it to `x.name` first, decided
   2026-11-30 on #2082), E264 symbol, removal of the `spec/code-map.toml` entry, pass and
   fail cases on interpreter and native.

## Spec changes

- 3.5 grammar: no modifier on a variant field (D1.4).
- 3.5 (R1069 paragraph): fields, the naming forms, literal and pattern rules, the cap, the new code (D1).
- 10.4 Reflection: the access module (D3), `x.(f)` (D6); Derives: unchanged, cited by D3.
- 10.6 and 20.6: `..` for a record with fields not visible at the site (D1.2).
- 17 `std.meta` (R939 paragraph): `hidden`, `vis`, `Vis`, the filter wording (D4, D5).
- 20.6 API evolution table: rows for a field that is not `pub` (D1.5).
- 25: the D1 code; E264 text unchanged.

## Open points

1. Yan Agent spelling of a field modifier in a class body is not checked by this draft (13, 14); if it is
   missing it is a D1 dependency.
2. A lint for a `pub` record none of whose fields are visible to dependents and which has no constructor
   function is left out.
3. Whether a later RFC adds an explicit access value (D3 option 3) is left open; nothing here blocks it.
