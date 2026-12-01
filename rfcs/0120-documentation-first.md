# 0120: Documentation first: every declaration documentable, one doc index, docs on hover

- Status: accepted
- Research: Study: documentation in programming languages, prior art and evidence for Yan (Claude Doc, 2026-11-30, listed in `docs/research/README.md`); a read of 13, 15, 16.5, 17.3, 18.9, 20.5, 21.4 and of `yan-ide`, `yan-lsp`, `yan-hir` and `yan-db/src/docs.rs` at main `47600d0`
- Rows: R1313 to R1322 (D6, D7, D13 and D14 land with their cases); codes E026, E145, W866; lenient notes N58 to N60

## Summary

The lead asked for Yan to be the most documentation-friendly language: every module, function, trait,
attribute, parameter, field and variant documentable with the least effort, shown on hover and turned into
generated docs. The spec is already ahead of most languages here. It has one hash-neutral `Doc` node per
position (R310, R844), item links resolved to hashes (R311), `ex` clauses and doc fences run as tests
(R315), generated outputs that are never authored, hermetic registry doc builds (R318), a JSON index and an
agent view (R312), coverage and doc lints (R317, R848), and Python docstring styles read and canonicalized
(R849). What is missing is mostly implementation, plus a short list of holes.

At main `47600d0`: there is no `yan doc` command; hover shows a local's type or an item's signature and
never its doc; HIR keeps an item doc as a plain string and none for fields, variants or parameters; the doc
lints re-read the source text. In the spec: Yan Agent has no doc position for `type` items (sums, aliases,
newtypes, capability sets), consts, impls or trait signatures written with `...`; 15 says Yan variants take
`---` docs above them while R847 says a variant has no doc position; docs cannot be read by reflection, so
`@derive(Cli)` needs `@help` text that repeats the field docs (a second representation, practice 12); and
nothing says what hover shows.

This RFC closes those holes and fixes the contract that ties docs to the editor and the generators. The
decisions below were taken on the lead's instruction to decide every item on the most long-term, evidence-based
option without waiting (message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30).
Evidence for each item is in the study.

## Decisions

### D1: every declaration has a doc position; `#:` documents any Yan Agent item without a docstring

Rule: every declaration a reader can name has exactly one canonical doc position in each surface. In Yan
Agent, a docstring stays the doc of a module, `def`, `class`, `trait` and `lemma`. A run of `#:` lines
directly above any other declaration is its doc: a `type` item of any form, a const, an `impl` block, an
`extern` item, a trait signature written with `...`, and the existing sub-item positions of R845. In Yan,
` --- ` lines above any declaration are its doc, as today. The complete table:

| Declaration | Yan Agent | Yan |
|---|---|---|
| module, package entry | module docstring | ` --- ` at the top of the file |
| `def`, method, `class`, `trait`, `lemma` | docstring | ` --- ` above |
| `type` (record, sum, alias, newtype, capability set) | `#:` above | ` --- ` above |
| const, `extern` item, `impl` block | `#:` above | ` --- ` above |
| trait signature with `...` body | `#:` above, or a docstring before `...` in the block form | ` --- ` above |
| parameter, type parameter | `Args:` entry or `#:` above (R846) | `Args:` entry or ` --- ` above |
| field, associated type, literal entry | `#:` above (R845) | ` --- ` above |
| variant | D2 | D2 |
| return value, yielded value | `Returns:`, `Yields:` (D3) | same |
| attribute function | its docstring (it is a `def`) | ` --- ` above |

The lenient reader accepts `#:` above a `def`, `class` or `trait` and moves it into the docstring, and a
docstring-like string statement directly after a const or a one-line `type` (the Sphinx and PEP 224
attribute-string convention) and moves it to `#:` above. Both emit a lenient note. A `#:` run and a
docstring for the same declaration is an error at the second one, as E280 is for parameters.

Options weighed: (1) `#:` above any item without a docstring (recommended; one lexical form, already
accepted for sub-items, the Sphinx convention Python tooling reads); (2) let every item take a docstring,
which needs a body-like block after one-line `type` and const items and changes the grammar of each;
(3) leave the gaps, which leaves sums, aliases and consts undocumentable in the surface agents write.

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30)
- Row: R1313; code E145

### D2: variants are documented in place, in a one-variant-per-line sum layout

Both surfaces gain a block layout for a sum: `type S =` then NEWLINE and an indented run of lines that
each start with `|` and hold one variant, with an optional doc above each variant (`#:` in Yan Agent,
` --- ` in Yan):

```yag
#: A shape on the canvas.
type Shape =
    #: A circle of radius `r`.
    | Circle(r: float)
    #: An axis-aligned square.
    | Square(side: float)
```

The one-line layout stays. `NEWLINE` after `=` decides the block layout, so the grammar stays LL(1) (R428).
The formatter prints the block layout when any variant has a doc or attribute and the one-line layout
fits within the line width otherwise. The `Variants:` section of R847 stays as a second spelling of the
same `Doc` node, kept by a spelling mark like `DocAbove` (R846), so existing docs keep their text and law 1
holds. This amends R847 and removes the contradiction between 15 and 18.9.

Evidence: Rust, Swift, Kotlin, OCaml, Haskell, Elixir, TypeScript and Zig document each variant in place;
a docs-in-a-section design (Javadoc `@param` style) drifts from the code, which is why W860 exists. The
leading-`|` block is the ML family's layout (OCaml, F#, Haskell), so it costs no new token.

Options weighed: (1) block layout plus the section as a kept spelling (recommended); (2) section only
(R847 as accepted 2026-11-05; variants stay the only declaration documented away from itself);
(3) block layout only, which rewrites every existing `Variants:` section.

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30); amends RFC 0035 D4
- Row: R1314

### D3: `Returns:`, `Yields:` and type parameters

Two tagged sections join R310's list: `Returns:` (prose about the result, for a function whose result is
not unit) and `Yields:` (for a generator). Type parameters take `Args:` entries under their names (`T:
text`) or a doc above them in a broken type-parameter list, so one section covers every parameter kind, as
KDoc's `@param` does. W860 extends: a `Returns:` on a unit function, a `Yields:` on a non-generator and an
`Args:` entry naming no value or type parameter all warn. The lenient reader's Google, NumPy and reST
`Returns`, `Yields` and `:returns:` forms canonicalize to these sections instead of staying prose (amends
the R849 note in RFC 0035, "Not proposed").

Options weighed: no return section (RFC 0035: "the type carries it"; but a `bool` or `int` result rarely
explains itself, and every surveyed system with structured docs has one); a separate `Type params:`
section (a second section for one idea).

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30)
- Row: R1315; W860 extended

### D4: inherited docs

A declaration without a doc shows, and the index records as inherited, the doc of the declaration it
stands for: an impl method takes the trait method's doc; a method of a `derived` impl takes the trait
method's doc; a `pub use` re-export takes its target's doc; an impl block without a doc takes no doc. A
written doc replaces the inherited one; the item page says "inherited from [Trait.m]" when it is used.
Inherited docs count as present for W830, W861 and D12, so implementing a documented trait needs no
copied prose.

Evidence: rustdoc and DocC inherit trait or protocol requirement docs; C# needs an explicit
`<inheritdoc/>` on each member. Copying text is a second representation.

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30)
- Row: R1316

### D5: a doc that attaches to nothing is a warning with a fix

A `#:` run or ` --- ` run that is followed by a blank line, a plain statement or the end of a block
attaches to no declaration. It is a warning, always on, whose fix turns it into a plain comment (`#` or
` -- `). Zig makes this a compile error; a warning with an autofix keeps the signal without failing a
build over a comment, which matters for model-written code (R567).

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30)
- Row: R1317; code W866

### D6: one structured doc index, computed once

The `Doc` trivia node of each position is parsed once, in the query database, into a structured record,
and every consumer reads that record: hover and signature help (D7), `yan doc` HTML, JSON and agent view
(R312), the doc lints (R317, R848, D5), `pack_context` and `query` (21.4), MCP tool descriptions (R984),
stage-0 reflection (D8), `yan review` and the coverage counts. Nothing re-reads source text for docs.

Shape (the frozen JSON schema of R312 is this record):

- `id`: item hash and node path (16.5), so a doc survives renames and moves;
- `summary` (first sentence), `body` (CommonMark AST with links resolved to ids), `sections` (`Args`,
  `Attributes`, `Variants`, `Returns`, `Yields`, `Fails`, `Uses`, `Panics`, `Safety`, `See also`) with
  each entry keyed by the id of the node it names;
- `inherited_from`: the id of D4's source, or none;
- `facts` generated by the toolchain, never authored: signature in each surface, `uses`, `fail`, `pre`,
  `post`, `ex`, `cost`, `@deprecated` with its replacement (D11), `since` (D11), layout, item hash, source
  span;
- `examples`: `ex` clauses and D10's attached examples, each with its generated output.

`yan review` lists doc-only changes in a section marked as needing no attention, so reviewers see them
without a doc edit changing any hash. HIR's `doc: Option<String>` fields are replaced by this record (one
fact, one representation).

Evidence: Elixir's EEP 48 docs chunk and Swift's symbol graph show that one machine-readable doc record
shared by the shell, the IDE and the site is what lets every tool agree; rustdoc JSON, kept unstable for
years, shows the cost of adding the record after the HTML generator.

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30)
- Row: pending; lands with its case in the stage 1 code PR (#2185), since its output is fixed by that code

### D7: the hover and editor contract

The language server MUST show, as Markdown in the reader's surface (R313):

| Cursor on | Hover shows |
|---|---|
| an item name, at its definition or a use | signature; `uses` and `fail` badges; deprecation with replacement; summary and doc; `Args`, `Returns` and other sections as a table; `pre` and `post`; the first three `ex` lines; inherited-from note; link to the item page |
| a parameter, or a named argument at a call | the parameter's type, default and doc |
| a field, at the declaration, an access, a constructor argument or a pattern | the field's type and doc |
| a variant, at a constructor or pattern | the variant's fields and doc |
| a decorator `@x(...)` | the attribute function's summary and its parameters' docs |
| an import path or module name | the module summary |
| an item link inside a doc | the target's summary |
| a local binding | its inferred type (as today) |

Signature help shows the active parameter's doc. Completion items carry the summary and deprecation.
Hovers on std items work the same way. Hover reads D6's record and never parses source.

Evidence: hover and quick help are where IDE users meet docs first (Xcode Quick Help, rust-analyzer,
Pylance, Elixir's language server); a hover that shows only the signature is the most visible gap.

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30)
- Row: pending; lands with its case in #2185, with the language-server case kind

### D8: docs are readable at stage 0, and a read bakes the text into the reader

`TypeInfo`, `FieldInfo`, `VariantInfo`, `FnInfo` (with its parameters) and `DeclInfo` gain
`doc: DocText | None`, where `DocText` is `summary: str` and `text: str` (the canonical Markdown). Docs stay
hash-neutral for the item that carries them. A `derived` body, attribute function or other stage-0 code
that reads a `doc` turns the text into a constant of what it produces, so the text is part of the produced
impl's or const's elaborated form and hash: editing a field doc changes the hash of the derived `Cli` impl
that printed it, and the verdict cache (R19) reruns the tests that reach it, while the type's own hash is
unchanged.

Consumers that use this at once: `@derive(Cli)` takes help text from the record, field and variant docs,
and `@help` becomes an override for when the help should differ from the doc (17, R694); `yan schema gen`
and the MCP input and output schemas (R984) put docs in each property's `description`; `Wire` error
messages may name a field's summary.

Evidence: Rust's clap derive reads `///` comments as help text and schemars reads them as JSON Schema
descriptions; pydantic added `use_attribute_docstrings` for the same purpose; Python, Elixir, Clojure and
Lean all expose docs to code. Each is a case of users refusing to write the same sentence twice.

Options weighed: (1) readable, baked into the reader (recommended); (2) docs in the item hash (a typo fix
would change identity and invalidate every downstream cache); (3) keep `@help` and the like (two
representations, practice 12).

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30); depends on RFC 0104 landing
- Row: R1318

### D9: authors write prose; the toolchain writes the rest

Anything the toolchain knows is generated and never asked of the author: signature, `uses`, `fail`,
contracts, `ex`, cost, layout, implementors, inherited docs, `since`. To make the prose cheap:

- a code action and `yan fix --doc [ITEM]` insert a doc skeleton at the canonical position: a summary
  line `...`, an `Args:` entry per parameter, a `Returns:` line, a `Fails:` entry per `fail` variant, an
  entry per field or variant; the same skeleton is an MCP tool (`doc_stub`) so an agent fills it;
- a summary of `...` counts as missing for W830, W861 and D12, so a skeleton cannot pass for a doc;
- `yan doc --coverage` reports item and sub-item coverage per module and the undocumented positions in
  order of how many callers each has, so the most-read gaps come first.

Evidence: Julia's DocStringExtensions (`$(SIGNATURES)`, `$(FIELDS)`) and IDE doc-stub generators exist
because authors skip docs that ask them to restate the signature; studies of API documentation failures
rank incompleteness and drift between code and docs as the most common and most harmful problems.

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30)
- Row: R1319

### D10: whole-program examples attached to an item

`@example(f)` on a top-level function with no parameters marks it as an example of the item `f`, resolved
like an item link. `yan doc` shows its body on `f`'s page with the output of running it, generated by
`yan test` under the test handlers (R315, R377) and never authored; `yan test` runs it as a test. An item
may have several; they are listed in source order. `ex` clauses remain the contract and stay first.

Evidence: Go's `ExampleFoo` functions with checked output, Kotlin's `@sample`, Zig's decl tests and
rustdoc's scraped examples all show that examples longer than one call are the most-asked-for doc content;
Go's naming convention breaks on rename, which a hash-resolved attribute does not.

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30)
- Row: R1320

### D11: deprecation names its replacement; `since` is computed

`@deprecated(since, note)` (20.5) gains an optional `use: path`, resolved like an item link and pinned
by hash. Hover, completion and item pages show it, W815 names it, and `yan fix` rewrites a call to it when
the replacement's signature accepts the same arguments (extending the inlining rule of 20.5). For a
registry package, the version in which each `pub` item first appeared is computed from the published
versions by the registry and `yan semver` and shown as `since`; authors do not write it. `@since` stays
authored in std (20) until std is versioned through the registry.

Evidence: pkg.go.dev computes "added in" from recorded API files; hand-written `@since` tags drift in
Javadoc and Elixir code bases. Rust's `#[deprecated(note)]` without a machine-readable replacement means
tools cannot migrate callers; clippy and IDEs added heuristics to recover it.

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30)
- Row: R1321

### D12: `yan publish` requires a summary on every `pub` item

`yan publish` and `--level release` refuse a package in which a `pub` item, after D4's inheritance, has no
doc summary, as they refuse a `pub` function with no `ex` (E601). Sub-item docs stay the opt-in W861; the
registry shows item and sub-item coverage on each package page.

Evidence: Elm refuses to publish a package with undocumented exposed values and its package docs are
complete as a result; CRAN's `R CMD check` warns on undocumented arguments and objects; Dart's pub.dev
score rewards documented API. A required one-sentence summary costs least and feeds hover, search and the
agent view.

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30)
- Row: R1322; code E026

### D13: math and callouts in the doc language

The doc language (R310) adds two GFM extensions that GitHub already renders: math (`$...$`, `$$...$$` and
`math` fences, TeX syntax) and alerts (`> [!NOTE]`, `[!TIP]`, `[!IMPORTANT]`, `[!WARNING]`,
`[!CAUTION]`). `yan doc` renders math to HTML at build time, so the site stays offline and needs no
script; hover shows math as source. Nothing else is added; R310's "no doc attributes, hidden fence lines
or per-fence flags" stands.

Evidence: Julia's Documenter, rustdoc users (via KaTeX headers) and scientific Python (Sphinx math) all
need math; Yan's numerics and finance targets (11, 17) need it more. DocC asides and GFM alerts show the
callout set that readers recognise.

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30)
- Row: pending; lands with its case in the stage 2 code PR (#2186)

### D14: type-directed search in the docs

The `yan doc` site's offline search and the MCP `query` tool search by type with `search_type` (21.4)
beside full text, so `Table[Trade] -> float` finds functions that take and return those types.

Evidence: Hoogle for Haskell and its use in practice; agents retrieve better with structured queries,
and retrieval of docs improves model code generation (DocPrompting).

- Decision: accepted as recommended (Antonio, "Accept everything", message `cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v`, 2026-11-30)
- Row: pending; lands with its case in #2186

## Not adopted

- **Docs as typed values** (Unison `{{ }}`, Racket Scribble, Lean Verso). Yan already gets their main
  benefits (links resolved to hashes, checked examples, generated outputs) inside Markdown, and a second
  expression language in docs costs syntax in both surfaces and model tokens. Revisit after 1.0 as a Yan
  Meta notation if a package needs it.
- **Doc attributes and generated doc text** (`#[doc = ...]`, macro-written docs). R310 stands; D8 lets
  code read docs, not write them.
- **Hidden items** (`#[doc(hidden)]`). Visibility (`pkg`, private fields) already decides what is public.
- **Stability tags** (`@unstable`, API Extractor's `@beta`). Rust's are std-internal and depend on a
  nightly channel Yan does not have; a 0.x version or `pkg` visibility serves the same purpose.
- **Inline per-parameter docs in a one-line signature** (Python's PEP 727 `Annotated[..., Doc()]`, not
  accepted upstream). Verbose and duplicative of `Args:` and the broken-signature form.
- **Docs on closure parameters and locals**. Nothing outside the body reads them.
- **Translated docs**. After 1.0.

## Staged plan

One issue per stage; each step runs on interpreter and native where it touches code, and none edits
`tests/` or `conformance/` outside a paired rows PR.

1. **Before M1 (with `yan doc`, R378).** D6 index in `yan-db`, replacing HIR's doc strings and the
   source-reading lints; D7 hover, signature help and completion; `yan doc` HTML, `--json`, `--agent`;
   D1 positions and the lenient forms in both readers and printers; D3, D4, D5, D9.
2. **M1b to M2.** D8 after RFC 0104 lands, with `Cli`, `schema gen` and MCP schemas switched to docs;
   D10; D13; D14; D2's block layout, with an R567 harness run before and after that shows no loss.
3. **With the registry (19).** D11's computed `since` and `use:` migration; D12 at publish and the
   registry coverage figures.

## Spec changes

- 13.1 and the Yan Agent grammar: `#:` above items (D1), the block sum layout (D2).
- 15: ` --- ` table of positions (D1), block sum layout (D2), resolving the variant contradiction.
- 14.4: lenient forms of D1 and D3.
- 16.5: walker paths for the block-layout variants and the spelling mark of D2.
- 17.3: `doc` on the reflection records (D8); 17 `Cli`: `@help` becomes an override (D8).
- 18.9: sections of D3, inheritance (D4), the index record and JSON schema (D6), hover contract (D7),
  skeletons (D9), `@example` (D10), math and alerts (D13), search (D14).
- 19 and 20.5: publish rule (D12), `use:` and computed `since` (D11).
- 21.4: `doc_stub`, docs in `pack_context`, `query` and MCP schemas.
- 25: codes for D1's double doc, D5, D12 and the extended W860.
