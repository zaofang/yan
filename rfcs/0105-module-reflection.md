# 0105: Module reflection: `info(module)`, `Module` and `ModuleInfo`

- Status: accepted
- Research: #2035 item 1 (gap issue of RFC 0103 stage 2, tracker #1968); RFC 0103 D3 and D4; RFC 0104 D1
- Rows: R1175 to R1177, R1187; code E294

## Summary

Spec 10.4 says "`info(module)` lists items", and RFC 0103 D4 says that list holds the items visible from the
access module by R1069. Neither says how a module is written as an argument, what the call returns, which
items count, or in what order. On main (7d68233, 2026-11-30) `std.meta` (17.3) has `info(t: Type)` only: no
stage-0 value denotes a module and no module reflection record exists, so the D4 filter has nothing to
filter and the item half of E264 has nothing to realize it. This RFC fixes the argument, the result, the
listed items, the completeness rule against attribute functions, the order, and what a hidden item reveals.
It proposes no implementation.

## Decisions

### D1: a module is a stage-0 `Module` handle

`std.meta` gains `Module`, an opaque stage-0 handle to a resolved module, and `info(m: Module) -> ModuleInfo`.
A module path where a `Module` is expected is a handle, as a type expression is where a `Type` is expected:
`info(billing.invoice)`, `info(http.client)` for a dependency (R1075), and a module alias (R1138) denotes its
target. Handles compare by module identity and are stage-0 only, under the rule that holds for `Type`. `info`
stays one `std.meta` name taking a `Type`, a function or a `Module`, as 10.4 already has it; this adds no
general overloading. A path that names no module is the existing resolution error at the argument.

Options weighed:

1. Opaque `Module` handle written as a path (recommended). The path is resolved by the rule that resolves
   every path, so a typo, a private module path and a dependency alias are diagnosed where written and by
   existing codes; a handle can be stored, compared and returned in reflection data (D3); stage-0 memo keys
   hash an identity, not text.
2. A `str` path, `info("billing.invoice")`. No new type, but the string is resolved by a second resolver, at
   stage 0, relative to a module that must be defined (the caller's, or the access module's), and a renamed
   module is found at evaluation, not at resolution.
3. No argument: only the current module can be reflected. Smallest, and enough for a registry, but a tool
   cannot walk a dependency's API, and 10.4's wording takes an argument.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1175

### D2: `ModuleInfo` is a record over `DeclInfo`

`ModuleInfo` is `path: str` (19.1, the path within its package), `items: list[DeclInfo]` and
`aliases: list[AliasInfo]` (D3). An item is the `DeclInfo` of RFC 0104 D1, so a declaration has one reflected
form whether an attribute function receives it or a module lists it. `DeclInfo` gains `vis: Vis`, the level the
item is declared with, as `FieldInfo.vis` is (R1170). `Subject` gains `Const(ty: Type)` for a constant; it is
`@non_exhaustive` already, so this breaks no `match`.

Options weighed:

1. `items: list[DeclInfo]` (recommended). One representation (practice 12); every later gain of `DeclInfo`,
   `TypeInfo` or `FnInfo` reaches module reflection unchanged; an attribute function and a module walker
   share helper code.
2. A new `ItemInfo` sum with its own copy of name, kind and signature. A second representation of a
   declaration that must track `DeclInfo` forever.
3. `items: list[str]`, names only. The caller cannot turn a name into a `Type` or a signature at stage 0, so
   the list is good for printing and nothing else.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1176

### D3: what is listed

`items` holds the named declarations of the module: functions (extern functions included), records, sums,
newtypes, traits and constants. A declaration `type M = mk(T)` whose right side reifies is listed under `M`
with the reified handle. Not listed: `impl` blocks, which have no name and are asked for with `implements`;
tests; sum variants, which are read through `info` of their sum.

Aliases are not declarations (R1135: "the alias is not a new item"), so they are listed apart:
`aliases: list[AliasInfo]`, `AliasInfo` being `name: str`, `vis: Vis` and `target: Subject`. A type alias
`type X = T` has `Type(ty)`, a `use` or `pub use` of an item the subject of that item, and one of a module
`Module(m: Module)`, a new `Subject` variant. Chains are followed to the target, as R1135 follows them.

Options weighed:

1. Declarations in `items`, aliases in `aliases` (recommended). `items` of all modules of a package holds
   each declaration once, so a walker never counts or generates for a thing twice, and `DeclInfo.module` is
   always the listed module; a tool that documents what a module offers reads both lists.
2. One list of every name in the module's name table. Simplest to state, but a re-exported item appears in
   two modules, `DeclInfo.name` and `DeclInfo.module` disagree with the name and module it was reached by,
   and every walker must deduplicate.
3. Declarations only, aliases not reflected. A facade module made of `pub use` lines (the R1135 use) then
   reflects as empty, and its dependents' API cannot be walked.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1176, R1177

### D4: the list is the module after its attribute functions ran

`info(m)` lists the items of `m` as checked: those written in source and those returned by the attribute
functions applied in `m` (RFC 0104 D4). The call is a stage-0 query that depends on every attribute
application of `m`. An application in `m` whose function reaches `info(m)` depends on itself; that is a
compile error at the application, with the stage-0 backtrace, never a partial list. Reading a listed `Type`
with `info` evaluates a type function only then, so listing alone does not force reification.

Options weighed:

1. Complete list, a cycle is an error (recommended). `info(m)` has one answer, the same from every module
   and at every point of the build, so the result of a stage-0 function still depends only on the function
   and its arguments (R143, RFC 0103 D3); a dependent sees the `pub` constants and types an attribute
   generated, which are part of the exported API (20.6). Cost: a dependency edge from the query to each
   application, and a cycle check; an attribute function cannot enumerate its own module.
2. Items as written in source only. No cycles and the least machinery, and an attribute function can list
   its own module. But generated `pub` items exist for every other purpose and are missing here, so a
   binding or documentation walker silently drops them (practice 13).
3. Whatever has been expanded so far. The answer depends on evaluation order, which the spec does not fix
   and the memo cannot key.

If the registry use (an attribute function that reads the written items of its own module) is wanted, it is
a later addition beside option 1, a second function or a flag on the request; it does not change option 1.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1187; code E294

### D5: order is by name

`items` and `aliases` are each sorted by `name`, by code point. A module's name table has no duplicate
names, so the order is total.

Options weighed:

1. By name (recommended). Moving a declaration within its file, or between files that are later merged,
   changes no dependent's stage-0 result, so it stays the non-breaking edit that 20.6 treats it as, and it
   invalidates no memo entry.
2. Declaration order, as `info(T)` lists fields. Field order is semantic (layout, positional construction);
   item order is not, and a generated item (D4) has no source position to order by.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1176

### D6: the filter is silent, and `ModuleInfo` has no `hidden`

Both lists hold what the access module (RFC 0103 D3) can name under R1069, as RFC 0103 D4 states: every item
for the module itself, `pkg` and `pub` items for another module of the package, `pub` items for a dependent.
`info(m)` never fails on visibility. Unlike `RecordInfo`, `ModuleInfo` carries no count of what was left
out. The item half of E264 keeps its text and is realized by this filter (RFC 0103 D6).

Options weighed:

1. No count (recommended). RFC 0103 D4 added `hidden` because a partial field list silently drops data and
   `layout` already shows the hidden fields exist. Neither holds for a module: nothing built from a module
   list is wrong for lacking a private helper, and nothing else reveals private items to a dependent. A
   count would make adding a private function observable to dependents and change their stage-0 memo keys,
   against 20.6, where items that are not `pub` are outside the exported API.
2. `hidden: int`, for symmetry with `RecordInfo`. Leaks exactly the fact visibility withholds.
3. `info(m)` fails when anything is hidden. Then no dependency can be reflected at all.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1176

## Spec changes

- 10.4 Reflection: the `Module` handle and how it is written (D1); "`info(module)` lists items" replaced by
  the D3 to D6 rules; the cycle rule beside the attribute execution rules (D4).
- 17.3 (`std.meta`): `Module`, `ModuleInfo`, `AliasInfo`, `DeclInfo.vis`, `Subject.Const`, `Subject.Module`,
  the filter and order wording (D2, D3, D5, D6).
- 20.6 API evolution table: reordering items and adding a private item change no dependent's reflection
  (D5, D6).
- 25: the D4 cycle code; E264 text unchanged.
- Rows, codes and cases are numbered in the implementation PR, each row with its conformance case: a `pkg/`
  case per access level (own module, package, dependent), one for a re-export facade, one for a generated
  item, and the fail case for the D4 cycle, on interpreter and native.

## Open points

1. `DeclInfo.module` is a `str` (RFC 0104 D1). An attribute function that wants the `Module` of its
   declaration has no way from the string to a handle. Changing that field's type amends an accepted item
   and is left to the lead; a `module_of` function is the additive alternative.
2. How a module names itself as a `Module` (a relative path form, or a keyword) is not checked by this
   draft against 13 and 15.
3. `info(f)` for a function is named by 10.4 and has no entry in 17.3 beyond `FnInfo`; parameter names and
   doc strings stay out of scope here as in RFC 0104.
4. Whether an item's doc comment and annotations belong on `DeclInfo` is left out; both are additive.
