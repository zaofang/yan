# 0106: The `derived` body of a trait

- Status: accepted
- Research: #2089 (decision issue), found under #2023 item 3; RFC 0104 D3 names user `derived` bodies as a prerequisite of `derived_impl`
- Rows: D1 R1181, D2 R1182, D3 R1183, D4 R1178, D5 R1179, D6 R1180 (R1175 to R1177 went to RFC 0105 first)

## Summary

Spec 3 and 15 give a trait an optional `derived` block and 10.4 says `@derive(Tr)` "instantiates it for the type with the defining module's access, then specializes it". Nothing says what the block contains when the trait has more than one method, what is in scope in it, which module "defining" means, or what is reported when it is wrong. On main (0b31233, 2026-11-30) both parsers read the block, the Yan lowering refuses it as not supported, and the nine std derives are written in the toolchain, so no program can give its own trait a `derived` body and `derived_impl` works for std traits only. This RFC fixes the shape and the rules. It proposes no implementation.

The direction of D1 was chosen on a decision card (Antonio, 2026-11-30, #2089): the block is a list of method definitions. The items below are the details that choice needs.

## Decisions

### D1: the block is a list of method definitions

A `derived` block holds function definitions in the form an impl's methods take, and nothing else. Yan Core: `"derived" "{" {Fn} "}"`. Yan: `"derived" NEWLINE INDENT {{attr} fundef} DEDENT`, as `impldef` writes its methods. This replaces `"derived" Block` in 3 and `"derived" "=" body` in 15: the keyword and its place in the trait stay, the content changes from statements to definitions. A trait has at most one `derived` block.

Options weighed:

1. Method definitions, impl form (recommended; direction chosen on the card). A trait of any size is covered, a definition reads exactly as it would in a hand-written impl, and the printer and formatter reuse the impl rules.
2. The block is the body of the trait's one required method. No grammar change, but a trait with two required methods cannot be derived.
3. `derived` on each signature (`sig derived = body`). Clear per method, but a trait's derive is then spread over its signatures and a partly derivable trait becomes writable.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1181

### D2: what the definitions must cover

Each definition names a method of the trait and has that method's signature, checked as an impl's method is. Every required method (one without a default body) is defined exactly once; a method with a default may be defined, and the definition replaces the default in derived impls. A missing required method, a second definition of one method, and a definition that names no method of the trait are compile errors at the trait, whether or not anything derives it. A trait with an associated type cannot have a `derived` block in this RFC.

Options weighed:

1. Checked at the trait, complete coverage (recommended). The author of the trait sees the error, not each user of `@derive`.
2. Checked at each `@derive`. Nothing to add to trait checking, but a broken trait compiles until someone derives it.
3. Allow `type Name = T` lines so traits with associated types can be derived. Needs a stage-0 type expression over `Self` in type position; deferred until a program needs it.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1182; code E292

### D3: what a derive produces

`@derive(Tr)` on a type `T`, and `derived_impl(Tr, T)`, each produce the impl of `Tr` for `T` whose methods are the block's definitions with `Self` bound to `T`, plus the trait's defaults for methods the block leaves out. For a generic `T` the impl is over the declaration's own type parameters. The produced impl is then checked exactly like a written one, coherence included. Its stable path is the existing `T.derived.Tr`.

A requirement on a field's type (the body calls `Tr` on a field) is checked per instance of a generic `T`, as the std derives are today, not through an implied bound on every parameter.

Options weighed:

1. Per-instance checking, no implied bounds (recommended). One rule for std and user derives; a parameter that no field uses in a way that needs `Tr` is not constrained.
2. Implied bound `P: Tr` on every type parameter. Checked once at the declaration, but rejects instances that would work and differs from what the std derives do.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1183

### D4: what a definition may use

A definition is ordinary code and may use the stage-0 forms that already exist: `info(Self)`, a reflecting `#for` over its fields or variants, `x.(f)`, `#if` and `#expr`. They are evaluated once per deriving type, at elaboration, before the impl is checked. The stage-0 limits apply per derive, and `@limit` on the deriving type raises them. No new stage-0 form is added.

An error inside the expanded body is reported at the `@derive` argument (or the attribute application for `derived_impl`), with the position in the `derived` block as a note. A field whose type does not satisfy what the body asks of it is reported at the field's type annotation, as the std derives report it.

Options weighed:

1. Existing stage-0 forms only, errors at the derive site (recommended). The user who wrote `@derive` sees the error where they can act on it.
2. Errors at the position in the trait. Points into code the user may not own.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1178

### D5: access and name resolution

Reflection in a `derived` body has the access of the module of the type that carries `@derive`, as 10.4 Reflection already states; `derived_impl` gives the same access. The sentence in 10.4 Derives that says "the defining module's access" is reworded to say this. Names in the body resolve in the trait's module (10.4 Hygiene, unchanged). The body can therefore read every field the deriving module can see and call only what the trait's module can name.

Options weighed:

1. The deriving type's module (recommended). It is what 10.4 Reflection and RFC 0103 already say, and a derive that could not see private fields would be useless for `Eq` or `Wire` shaped traits.
2. The trait's module. Never widens access, but a derive then covers public fields only.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1179

### D6: std traits and surfaces

The std derivable traits keep their toolchain implementations; rewriting them as written `derived` blocks is later work and must not change any output. Deriving a trait with no `derived` block, or an auto trait, stays the existing derive error. Yan Core and Yan write `derived` blocks (L5); Yan Agent applies derives and cannot write one, as section 1 already says.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1180

## Spec changes

- 3 (Trait grammar) and 15 (traitdef): the block's content (D1).
- 10.4 Derives: coverage (D2), the produced impl and per-instance checking (D3), stage-0 forms and where errors are reported (D4), the access sentence (D5).
- 17.3: `derived_impl` on a trait of any module that has a `derived` block.
- 25: the new D2 diagnostics.
- Rows, codes and cases are numbered in the implementation PR, each row with its case.

## Out of scope

- Associated types in a derived trait (D2 option 3).
- Rewriting the std derives as `derived` blocks (D6).
- Configuring a derive through annotation payloads (RFC 0104, out of scope there too).
