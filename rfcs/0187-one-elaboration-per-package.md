# 0187: One elaboration per package

- Status: accepted
- Research: the measurements, pass inventory and prior art below, 2026-12-11 (#2422 step 2); decision #3457
- Rows: none. This changes how `yan check` and the backends schedule elaboration, not what any
  program means or which diagnostics it gets (CONTRIBUTING, "What needs an RFC": performance work and
  internal refactors). D2 makes the second half of that sentence a tested invariant.

## Summary

`yan check` elaborates every module of a package as its own root, and each root copies whole every
sibling item it reaches (`package::link`), then lowers, checks and hashes that copy again. A module
that many others reach is elaborated once for each of them, so a package of M modules costs
O(M²) in its own size. This RFC makes the package the unit of elaboration: every item is
elaborated, checked and hashed once per `yan check`, in the context of the module that declares
it, and each file's diagnostics are the unit's diagnostics on that file's items. Modules stay
namespaces and visibility boundaries (RFC 0084); they stop being compilation boundaries inside a
package. Cross-package dependencies are unchanged (R1075).

## Measurements

S3 generator (`bench/s3/gen.py yan DIR M F`: M modules of F functions, module i calls module
i-1), `yan check`, release build of main cf1b4775 with #3430, #3439, #3444, #3453 and the first
version of #3449 applied, cloud host (Xeon 2.1 GHz, 4 vCPU), 2026-12-11. On #2422's first
measurement (main 52517fd9, 2026-12-01) 16 modules took 8.89 s.

| program | functions | instructions (callgrind) | wall |
|---|---:|---:|---:|
| 1 module of 400 | 400 | 2,909,990,167 | 0.43 s |
| 1 module of 800 | 800 | 5,849,983,520 | 0.82 s |
| 8 modules of 50 | 400 | 7,009,197,403 | 0.90 s |
| 16 modules of 50 | 800 | 23,661,869,034 | 3.34 s |
| 32 modules of 50 | 1,600 | | 13.47 s |

One module is linear: 800 functions cost 2.01 times 400. Split into 16 modules, the same 800
functions cost 4.0 times as much as one module. Doubling the module count, and the code with it,
multiplies instructions by 3.4 from 8 to 16 modules and wall time by 4.0 from 16 to 32, so 32
modules check in 13.5 s where one module of the same 1,600 functions would take about 1.6 s
(estimate, at the one-module rate).

Where the instructions go, inclusive, at 16 modules and at one module of the same 800 functions:

| phase | 16 modules of 50 | 1 module of 800 | ratio |
|---|---:|---:|---:|
| `yan_elab::elaborate_pkg` | 13,281,491,794 | 2,871,483,775 | 4.6 |
| `yan_check::check_in` | 7,094,741,085 | 1,489,602,054 | 4.8 |
| `yan_core::hash::hash_module` | 3,059,618,405 | 639,040,760 | 4.8 |
| `package::link` | 974,043,095 | 231,011,687 | 4.2 |

Every phase pays the same factor: the cost is the repetition, not one slow pass. Five fixes take
the superlinear parts out of the per-module work itself: #3435 (spelling marks, merged), #3439 (W801
scopes), #3444 (the linker's own names), #3449 (the std body lookup) and #3453 (the linker's locals
probe). The factor left is the number of roots that re-elaborate each item.

## What a root re-elaborates, and why

An inventory of every pass that reads a sibling item while elaborating or checking a root (pass
map for #2422, 2026-12-11; file references at main c9271739):

- **Needs the body, not a summary:** stage-0 constants, type functions and attribute functions
  (stage0.rs, typefn.rs, reify.rs, attrfn.rs); `Nat` templates instantiated from the callee's HIR
  (lower/calls.rs); cost refutation, which runs the interpreter (cost.rs); the backends, which
  compile the root together with its closure.
- **Reads the body for an interprocedural fact:** `fail` inference (infer_fail.rs), cost proofs
  (cost_proof.rs), guard E323's may-wait fixpoint (guard.rs), spin W814 (spin.rs), profiles E320
  and kernel reach (profile.rs), yan-check's generic facts and call-graph reach (inst.rs, lib.rs).
- **Needs the signature only:** views E402/E414 (`lent_positions`), capability inference (already
  in the HIR signature).
- **Root-dependent by construction:** a pulled item's spans are shifted by `PULLED`; elaboration
  drops pulled diagnostics (lib.rs, attrfn.rs, reify.rs, derived.rs); check_in keeps them and
  yan-db moves them back to the declaring file (`unlink_pulled`); the linker qualifies a pulled
  item's names and skips some checks on it ("a copied item's own module reports its own
  references"); `Options` (surface, strictness, ffi, library) are the root file's, so a `.yn`
  item pulled into a `.yag` root is elaborated with the root's options.

So most passes need sibling bodies in some form. A per-module interface that carried only
signatures would not remove the re-elaboration; one that carried every body and every
interprocedural summary is the elaborated package itself.

## Prior art

- **Rust.** The crate is the compilation unit. Modules inside a crate are namespaces and may refer
  to each other in cycles; `cargo check` type-checks each item of the crate once. Across crates,
  dependents read crate metadata (`rmeta`: "anything that's needed to be known when a path
  references something inside a crate dependency", with MIR where code generation needs it),
  never the dependency's source. rustc's query system caches per item inside the crate
  (rustc-dev-guide, "Libraries and metadata" and "Queries").
- **Go.** The package (all its files) is checked together. Importers read export data: "type
  information for all exported declarations", IR for function bodies that are inlining
  candidates and for generic bodies "that may be instantiated in another package", and a summary
  of escape analysis on parameters (`cmd/compile/README`). Import cycles between packages are
  refused, so there are none to schedule.
- **Swift.** The module is the unit. In per-file mode each frontend job type-checks one file but
  "type-checking one file can sometimes require partially type-checking others", and on targets
  with many files "the compiler spends too much time doing repeated work" (swift-dev, "Thoughts on
  a hypothetical multiple primary file mode", 2017), which is why teams build with whole-module
  mode. This is the cost yan pays today, at the level of modules.
- **GHC and OCaml.** The module is the unit, and a dependent reads the dependency's interface
  (`.hi` with types and unfoldings, `.cmi`/`.cmx`) instead of its source. Both refuse module cycles
  unless broken by hand ("Every loop in the module import graph must be broken by a
  `{-# SOURCE #-}` import", GHC user's guide, separate compilation).

Two designs come out of this: interfaces between modules (GHC, OCaml) or one unit per package with
interfaces only between packages (Rust, Go, Swift). Yan allows module cycles inside a package
("the elaborator orders items and not modules", RFC 0084 D6) and rejected separate interface files
(RFC 0084, Rejected: "`pub`, `pkg` and `yan api` give the same view without a second file to keep in
step"). It already has a cross-package boundary with its own manifest (R1075). The Rust
and Go shape fits all three.

## Decisions

### D1: the package is the unit of elaboration

Options weighed:

1. **Per-module interfaces** (GHC, OCaml). Each module is elaborated once and exports its
   elaborated items with the summaries its dependents need. The inventory above says the export
   needs bodies for stage 0, templates, cost refutation and the backends, and about ten
   interprocedural summaries, each a new representation of a fact the elaborator already computes
   (practice 12). Module cycles need their strongly connected components elaborated together
   anyway.
2. **Cache each pulled item's elaboration** and splice it into every root. It needs the same
   root-independence as option 3 and keeps the repeated linking, checking and hashing.
3. **One elaboration per package** (Rust, Go, Swift). Every item of the package is elaborated,
   checked and hashed once, in its own module's context. Cycles need nothing extra.

Recommendation: option 3. It is the only one that makes the cost linear without new summary
formats, it matches RFC 0084's model of modules, and the per-item salsa caching of 18
("caches per item and per instantiation", #1120) refines it later for incremental work, as
rustc's queries do inside a crate.

- Decision: accepted under the standing acceptance rule (lead, 2026-11-30, #2437), 2026-12-11,
  decision #3457.
- Row: none.

### D2: an item's result does not depend on the root

An item's lowered Yan Core, its hash and its diagnostics MUST be the same whatever module of its
package is elaborated as the root, and the same as in the package unit. Every check runs in the
context of the item's own module: its visibility, its own names, its file's `Options` (surface,
strictness, ffi, library). This is the property that lets D1 split one elaboration into per-file
diagnostics, and it is checked by a test that elaborates each module of multi-module fixtures as
the root and compares every item it shares with the package unit.

Today's code does not guarantee this: a pulled item is elaborated with the root file's `Options`, so
a `.yag` item pulled into a `.yn` root is lowered under the `.yn` rules (#3466), its diagnostics
dropped because its own module reports them, and the linker and a few passes skip copied items.
Every difference the test finds is a bug under this rule, fixed before D3 switches `yan check` over.

- Decision: accepted under the standing acceptance rule, 2026-12-11.
- Row: none.

### D3: what each command elaborates

- `yan check` with no files, the IDE and the MCP diagnostics tool elaborate the package unit once
  and give each file the diagnostics on its own items.
- `yan check FILE...` elaborates the unit made of the closure of the named files. A leaf file costs
  its closure, as today. Each item's diagnostics are the same either way, by D2.
- `yan run`, `yan build`, `yan test` and `yan profile` elaborate the closure of their root, as
  today, through the same unit code, so the backends see the same items.

The unit is the package's modules (or, for `yan check FILE...` and the run commands, a closure).
Each item is elaborated with its own module's `Options` (surface, strictness, ffi, library): yan-db
gives the unit each module's options, and lowering sets them per item. One set of options per unit
would not do: a unit per kind still copies across kinds, and a `.yn` root lowers a copied `.yag`
`int(s)` under `strict` today, a false E201 that stops a valid package (#3466). With options per
item, one unit covers the package whatever its kinds, and its cost stays one pass. A unit's
elaboration is one salsa query keyed by its modules, so the files of a unit share it.

- Decision: accepted under the standing acceptance rule, 2026-12-11.
- Row: none.

### D4: a stop inside the unit

Some elaboration stops are unit-wide today (a link error, an `Unsupported` that returns early).
In a package unit such a stop would hide every other file's diagnostics. When the unit stops, each
module it covers is elaborated as the unit of its own closure, which is today's behavior and cost.
By D2 the diagnostics are the same; only the time differs, and only in packages that stop.

- Decision: accepted under the standing acceptance rule, 2026-12-11.
- Row: none.

### D5: the target

At fixed code per module, `yan check` instructions grow linearly in the number of modules: on the
S3 programs, 16 modules of 50 functions cost at most 1.2 times one module of 800. The figure is
recorded in the PR that switches `yan check` over and in the bench baseline (#350).

- Decision: accepted under the standing acceptance rule, 2026-12-11.
- Row: none.

## Plan

Each step is its own issue and PR, under `ms:M2a`, and each keeps every gate green.

1. #3458: the D2 test. Elaborate each module of multi-module fixtures as the root and compare the
   items it shares with every other root; once the unit exists (step 3), compare each root with the
   unit too. Differences found become numbered items in a gap issue.
2. #3459, #3465, #3466: fix the differences the test finds (a package check printed a sibling's
   error once per root that reaches it; a copy lost its module's free subscript; a copy took the
   root's options), and let a unit report a copied item as its own:
   keep its diagnostics and run the passes that today skip copies (the linker's checks, reify,
   attribute functions, derived checks). Each fix lands with its fixture.
3. #3460: the unit query in yan-db (D3) and the stop rule (D4), with `yan check` on it. The S3
   figures go in the PR (D5).
4. #3461: `yan run`, `yan build`, `yan test` and `yan profile` on the same unit code, and the
   per-root path for package code deleted.

## Spec changes

None. 18.1's description of `yan check` and 18's incremental-build paragraph already fit: the unit is
how the elaborator schedules the per-item work that 18 describes.
