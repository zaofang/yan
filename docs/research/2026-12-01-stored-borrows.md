# Stored borrows: should yan let records and closures hold views? (S5)

Study S5 (#2439), 2026-12-01. yan at main 17d8a766 (2026-12-01). Benchmarks: `bench/s5/` (programs,
harness, probes, raw `results.json`; method and full table in [`bench/s5/README.md`](../../bench/s5/README.md)).
S1 run records: project files (816 yan task runs, not committed). Sources read 2026-12-01. Figures
marked "estimate" are estimates.

## Question

Spec 4.5 to 4.7 keep views (`View[T]`, `MutView[T]`, `StrView`), guards and `Ref` second-class: they
are never stored in data that escapes, and a function returns one only `from` named parameters.
Should yan instead let records and closures hold borrowed views (stored borrows, as Rust, Mojo and
Swift do), and what does the current rule cost?

## Answer

Keep views second-class. Reject lifetime or origin parameters (Rust, Mojo) and Carbon's shared
mutable pointers. Do three things, in order:

1. Enforce the rule it already states (#2444). The checker misses two escapes today: a view of an
   owned local returned without `from`, and a record holding such a view. Fix it with one source set
   per value, computed once by flow analysis, the structure Carbon P8118 uses for place sets.
2. Make views real (#2446). `View[T]` is lowered as `List[T]` and `StrView` and `MutView` are not
   implemented, so every view is a copy. That copying, not the rule, is what the benchmarks measure:
   the Rust-shaped yan programs cost 1.26x to 4.6x the instructions of the index workarounds.
3. Specify the narrow form 4.5 already implies (#2445): a record, sum or closure that holds a view is
   second-class, its sources are the union of its fields' sources, and it is returned `from` its
   sources. No lifetime names, no markers. This is Swift's `~Escapable` split and Hylo's remote parts.

Decided under DL17 (standing acceptance) on this evidence: no published or measured LLM data favours
stored borrows, the only data that exists (Rust) shows lifetimes as a persistent error class, the full
form needs a new proof architecture for T2, and the narrow form covers the four benchmark programs'
Rust designs except the cyclic graph, which `Ref` in an arena or indices already cover.

## Benchmarks

Four programs Rust writes with stored borrows, each in idiomatic Rust and in Yan (`.yn`) twice:
variant A keeps the Rust shape as far as yan accepts it, variant B is the usual workaround (offsets
or indices, source passed as a parameter). Output identical to Rust's. Cranelift executables, callgrind
instructions, median wall of 5, dhat allocations, main 17d8a76, 2026-12-01:

| program | Rust | Yan A (Rust shape) | Yan B (workaround) | A / B |
|---|---|---|---|---:|
| lexer (`Token<'a>`, `HashMap<&str,_>`) | 75M, 15 ms, 55 allocs | `copy`: 911M, 89 ms, 2.0M | `idx`: 723M, 70 ms, 1.6M | 1.26x |
| csv (`Record<'a>` of `&str`) | 117M, 19 ms, 60 | `split`: 1,566M, 143 ms, 3.1M | `idx`: 811M, 70 ms, 1.7M | 1.93x |
| iter (`Windows<'a>` in an adapter) | 44M, 7 ms, 11 | `viewfield`: 1,647M, 119 ms, 2.8M | `idx`: 359M, 42 ms, 50 | 4.6x |
| graph (`&'a Node` edges, BFS) | 59M, 21 ms, 65k | `arena` (`Ref`): 785M, 251 ms, 2.5M | `idx`: 373M, 93 ms, 0.6M | 2.1x |

Lines of code: the yan versions are 35 to 75 lines against Rust's 50 to 86; the workarounds are no
longer than the Rust, which spends lines on lifetimes, `impl Iterator` and `RefCell`.

Reading:

- The rule's own cost is the A/B column, and it is copies: `iter/viewfield` is Rust's design and
  compiles, but each window is a 16-element copy because a view is a list. With zero-copy views
  (#2446) variant A should approach variant B. `graph/arena` pays `Ref.get` copying the node on
  every read (#2308).
- Most of the gap to Rust is not the rule: `lexer/idx` and `iter/idx` force almost no copies and
  still run 9.6x and 8.1x Rust's instructions (runtime allocations per token, codegen). That is
  backend work, tracked separately.
- Other costs found: `xs[i].append(v)` copies the inner list out and back (#2449); the interpreter
  deep-copies every `let` list argument, which makes loops quadratic (#2447); the machine backend
  lacks `io.read_all` (#2448).

The probes (`bench/s5/probes/`, 25 files) show what is accepted today: a record with a `View[int]`
field compiles but holds a copy; returning it `from` a parameter inserts `copy`; returning it without
`from`, or over a local, is accepted where 4.5 asks for E414 (#2444); `StrView` and `MutView` give
E017; an escaping closure capturing a view gives E406 as specified.

## yan today

- 4.5: `View[T]`, `MutView[T]`, `StrView` are second-class. They MUST NOT be stored in a record,
  container or closure that escapes, or outlive their source (E414). A function returns a view only
  with `from p, q`. "Any type that contains a view (tuple, `Option`, `List`, sum, record, closure,
  iterator adapter) is second-class and carries the view's sources." `-> List[View[u8]] from text` is
  legal. Lending iterators via `next(self: inout) -> View[T] from self`.
- 4.6: an escaping closure may not capture a view, `inout`, `var` by reference, guard or capability (E406).
- 4.7: L4 `Ref[T]` is `from arena`, stored only in data `from` the same arena (E414).
- 26 decision log, "Memory": chosen "second-class views"; rejected "tracing GC; Perceus RC; borrow
  checker with lifetimes"; reason "deterministic and fast, with no lifetimes for people or models to
  get wrong".
- Note: the 4.5 sentence already makes a record that contains a view a legal second-class value. What
  the spec does not say is how a nominal record declares a view field, how its sources are inferred at
  construction, and how they flow through a `from` return. The archived v0.3 text said it directly:
  "Records with view fields are themselves second-class and inherit the rule"
  (`spec/archive/v0.3.md:572`).

### Probe of the status quo (finding)

`yan check` on hand-written files (the same cases are probes p05 and p06 in `bench/s5/probes/`), binary of 2026-11-30:

| program | spec says | toolchain |
|---|---|---|
| `def leak() -> View[int]: xs = [1, 2, 3]; return xs` (yag) | E414 | accepted, `yan run` prints 3 |
| `class Tok: text: View[int]`, `leak_rec() -> Tok` returns `Tok(text=xs)` over a local list (yag) | E414 | accepted, runs |
| same two in yn (`type Tok = { text: View[int] }`) | E414 | accepted |
| `first(xs: View[int]) -> Tok from xs` returning `Tok(text=xs, kind=1)` | legal (4.5) | accepted |
| conformance `e414_view_escapes.yag` (view of local via a `from` call) | E414 | E414 |

Why: Yan Agent elaboration maps `View[T]` to `Ty::List` (`crates/yan-elab/src/lib.rs:695-704`) and
the escape check is name-based, covering a returned local that `borrows` tracks, a call whose callee
has `from`, and std methods `from self` (`crates/yan-elab/src/lower/calls.rs:591-697`,
`lower/borrows.rs`). An owned local that is coerced to a view, and a view stored in a record, are not
tracked. Native has no `View`/`MutView` lowering outside FFI (RFC 0088 line 16;
`crates/yan-mir/src/ffi.rs`), so today the gap is not observable as a dangling pointer. It becomes one
once views lower natively. Whatever option is chosen, the status quo is not yet fully enforced. This
gap is filed as yan issue #2444.

## Survey of designs

### 1. Rust: lifetime parameters on struct fields (baseline)

- Source: `struct ImportantExcerpt<'a> { part: &'a str }`. The instance "can't outlive the reference it
  holds" (Rust Book 10.3, https://doc.rust-lang.org/book/ch10-03-lifetime-syntax.html).
- Annotate: every struct holding a reference declares a lifetime parameter, and every use of the type
  names or elides it. Functions get three elision rules, and anything outside them needs annotations
  (same source).
- Static vs run time: fully static (borrow checker). No run-time cost.
- Formal: Oxide gives a syntactic type-safety proof of borrow checking, with lifetimes as
  "approximation of the provenances of references" (https://arxiv.org/abs/1903.00982). RustBelt
  machine-checks λRust in Iris/Coq with a dedicated lifetime logic: full borrows, lifetime tokens,
  inheritances, fractured borrows (https://people.mpi-sws.org/~dreyer/papers/rustbelt/paper.pdf).
- Maturity: shipped, stable since Rust 1.0.

### 2. Mojo: origins

- Source: an origin is a type parameter. Std `Span` is
  `struct Span[mut: Bool, //, T: AnyType, origin: Origin[mut=mut]]`
  (https://mojolang.org/docs/std/memory/span/Span/). A user struct takes `struct ImmutRef[origin: ImmOrigin]`.
  Returns name the origin of an argument or field path:
  `def as_ptr(mut self) -> Pointer[String, origin_of(self.o_ptr[])]`, and `origin_of(a, b)` is a union
  (https://mojolang.org/docs/manual/values/lifetimes/).
- Annotate: origin parameters on any struct that holds a reference. At call sites they are mostly
  inferred (`var ptr = Pointer(to=a)`). Signatures write `origin_of(...)` or `ref[...]` (same source).
- Static vs run time: static ("origins are symbolic"). Escape hatches: untracked origins for `alloc()`
  memory, and wildcard origins that switch off ASAP destruction and argument-exclusivity checks (same
  source). Mojo 1.0 added diagnostics for reference invalidation, such as a reference into a `List`
  across `append` (https://modular.com/blog/modular-26-5-mojo-1-0-is-here). Span `unsafe_get` is
  unchecked, and safe access is bounds-checked (Span doc above).
- Run-time cost: none for origins.
- Maturity: shipped. Mojo 1.0 was released 2026-08-11 (blog above). The docs make no explicit
  memory-safety claim for stored references (lifetimes page).

### 3. Hylo: mutable value semantics, subscripts, remote parts

- Source: references are second-class. Subscripts `yield` a projection for the caller's access, with
  "exactly one `yield` statement on every possible execution path"
  (https://docs.hylo-lang.org/language-tour/subscripts). Hylo has no lifetime annotations, which
  "simply do not exist in Hylo" (https://github.com/hylo-lang/hylo-lang.github.io/blob/main/index.md).
  The stored-borrow extension is remote parts, from a 2022 design note:
  ```
  type S { var part: remote inout Int }
  type Slice<Base: Collection, base_access: access = sink> {
    var base: remote base_access Base
    var region: Range<Base.Index>
  }
  ```
  An initializer argument passed to a remote parameter forms a lifetime bound, and "`remote sink T`
  is equivalent to `T`"
  (https://github.com/val-lang/val/blob/8d4dadc3ecb3d8f098a4e4f12139eb8bcd3950e4/Docs/RemoteParts.md?plain=1).
- Annotate: `remote <access>` on the field. The access can be a type parameter. No named lifetimes.
- Static vs run time: static. An abstract interpreter over Hylo IR checks lifetimes modelled as ghost
  instructions ("Borrow checking Hylo", IWACO 2023,
  https://2023.splashcon.org/details/iwaco-2023-papers/5/Borrow-checking-Hylo).
- Run-time cost: none claimed.
- Formal: MVS core paper, JOT 21 (2022) (https://research.google/pubs/mutable-value-semantics/).
- Maturity: research. Hylo is "not ready to be used yet" (home page). Remote parts appear only as a
  2022 design note, and its implementation status is not stated. Its design is the closest of the six
  to yan's own (4.4 subscripts are Hylo's).

### 4. Swift: `~Escapable`, lifetime dependencies, `Span`

- Source: a nonescapable struct may store nonescapable fields, and an escapable one may not
  (SE-0446, https://github.com/swiftlang/swift-evolution/blob/main/proposals/0446-non-escapable.md):
  ```swift
  struct NonescapableStruct: ~Escapable { var nonesc: Nonescapable } // OK
  struct EscapableStruct { var nonesc: Nonescapable }               // error
  struct Box<T: ~Escapable>: ~Escapable { var t: T }
  extension Box: Escapable where T: Escapable { }
  ```
  "Escaping closures cannot capture nonescapable values" (same source). Dependencies are declared on
  the producing function or initializer, never as a type parameter: `@lifetime(borrow self)`,
  `@lifetime(copy value)`, `@lifetime(&x)`, `@lifetime(immortal)`. `borrow self` is the default for
  getters and for methods with no parameters (pitch #3, 2026-02-25,
  https://forums.swift.org/t/pitch-3-compile-time-lifetime-dependency-annotations/84968). Several
  constraints on one target make it depend on all of them (pitch #2,
  https://forums.swift.org/t/pitch-2-lifetime-dependencies-for-non-escapable-values/78821). The pitch
  thread itself contrasts this second-class model with Rust's first-class lifetimes (pitch #3).
- Annotate: `~Escapable` on the type. `@lifetime(...)` on functions and initializers that return one,
  unless a default applies. No lifetime names on types.
- Static vs run time: lifetimes and escape are static. `Span` has "always-on bounds checking" with an
  `unchecked:` variant (SE-0447,
  https://github.com/swiftlang/swift-evolution/blob/main/proposals/0447-span-access-shared-contiguous-storage.md).
- Run-time cost: bounds checks only.
- Maturity: SE-0446 and SE-0447 are implemented in Swift 6.2. `@lifetime` is still experimental,
  spelled `@_lifetime` behind the `Lifetimes` feature (pitch #3). `Ref`/`MutableRef`
  (`~Escapable`) are implemented in Swift 6.4 with `@_lifetime` (SE-0519,
  https://github.com/swiftlang/swift-evolution/blob/main/proposals/0519-ref-mutableref-types.md).
- Fit: this is yan's 4.5 rule ("any type that contains a view is second-class") made explicit at the
  declaration, with conditional escapability for generics.

### 5. Vale: generational references and regions

- Source: any struct may hold a non-owning `&T`. Each allocation carries a generation, and each
  dereference of a non-owned reference compares the remembered generation
  (https://verdagon.dev/blog/generational-references). Regions add `struct Ship<x'> { dock &x'Dock; }`,
  `pure` functions and `<r'>` markers, and inside an immutable region generation checks are skipped
  (https://verdagon.dev/blog/zero-cost-borrowing-regions-overview).
- Annotate: nothing for safety. Regions are opt-in and only for speed.
- Static vs run time: safety is checked at run time, with a fault on mismatch. Regions remove checks
  statically.
- Run-time cost: +10.84% over unsafe on BenchmarkRL, against +25.29% for RC. The author reports no
  observable overhead with regions and linear style (generational-references post).
- Maturity: research. The latest release is 0.2 (2022-05-10). Generational references were done in
  0.1 (2021). Regions were prototyped in 2023 and are incomplete (https://vale.dev/roadmap).

### 6. Koka and Roc: Perceus reference counting with reuse

- Source: there are no borrows to store. A heap value is a counted reference, storing it is a `dup`
  (increment), and reuse analysis turns unique updates into in-place ones (FBIP). The calculus has a
  borrowed environment Δ beside the owned Γ, `dup` may come from Δ, and `drop` only from Γ (Perceus,
  PLDI 2021, https://microsoft.com/en-us/research/uploads/prod/2020/11/perceus-tr-v4.pdf). Roc infers
  borrowing (yan study `docs/research/2026-11-30-roc.md`).
- Annotate: nothing.
- Static vs run time: memory safety needs no borrow check. Counts and reuse run at run time.
- Run-time cost: RC operations on every share. Atomic-only RC cost 5% to 59% in the paper's
  benchmarks, so Koka avoids atomics on the fast path with a thread-shared flag. Koka is within 10% of
  C++ on rbtree (TR).
- Maturity: Koka shipped as a research language. Roc is mid-rewrite with 0.1 unreleased (Roc study).
- Fit: yan rejected Perceus RC (decision log, 26). yan already has the opt-in form: `Share`/`Rc`/`Arc`
  with `share x` (4.2), plus static reuse (`@fip`, R456). "Store a counted alias instead of a borrow"
  is available today.

### 7. Carbon: place sets, ownership and flow-sensitive permissions (proposal #8118)

Sources, read on 2026-12-01 from `trunk`:
- P8118, "Memory safety intro"
  (https://github.com/carbon-language/carbon-lang/blob/trunk/proposals/p008118-memory-safety-intro.md).
- The model it adds to the safety design
  (https://github.com/carbon-language/carbon-lang/blob/trunk/docs/design/safety/README.md).
- P5914, safety strategy
  (https://github.com/carbon-language/carbon-lang/blob/trunk/proposals/p005914-updating-carbon-s-safety-strategy.md).
- P5434, `ref` parameters and `bound`
  (https://github.com/carbon-language/carbon-lang/blob/trunk/proposals/p005434-ref-parameters-arguments-returns-and-val-returns.md).
- P8110, removing `bound`
  (https://github.com/carbon-language/carbon-lang/blob/trunk/proposals/p008110-remove-bound.md).
- Values and pointers design
  (https://github.com/carbon-language/carbon-lang/blob/trunk/docs/design/values.md).
- Roadmap (https://github.com/carbon-language/carbon-lang/blob/trunk/docs/project/roadmap.md).

P8118 builds on Google Drive "Safety Unit" documents (No. 11 to 25). I did not read those: they are
working notes, not proposals. The PR page (https://github.com/carbon-language/carbon-lang/pull/8118)
could not be read (rate limit). Its merge date is unknown; the text is on `trunk` and in the design
README.

- **Model.** Type safety is compile time. Initialization safety is hybrid: per-type "unformed state"
  plus flow-sensitive tracking. Spatial safety is checked at run time, with library bounds checks on
  even in release builds; pointers cannot be indexed and raw arithmetic is `unsafe`. Temporal and
  data-race safety are compile time through the type system. The README says the model "largely
  matches Rust's" at that level and differs in the details. The mechanisms are listed below (design
  README, "Compile-time enforcement").
  - Place sets: compile-time names for run-time locations.
  - Alias tracking: "the signatures of functions and type definitions" say which pointers may point
    to which place sets.
  - Safety effects on function returns, e.g. an `invalidate` effect carrying a place set.
  - Ownership, single or reference-counted.
  - Type and place capabilities, including `const`.
  - Flow-sensitivity, so local pointers may omit their place set.
  - Erasure of all safety information before lowering.
- **References and lifetimes.**
  - There are no lifetime parameters. A pointer's type has a place set, which is "what it may point
    at", not a scope.
  - `T*` is the only first-class indirection (non-null, no arithmetic). It is an ordinary type, so it
    may be a field.
  - `ref` bindings (P5434) are second-class: "a `ref` binding, like a value binding, can't be used in
    fields of classes or structs", because "we did not see enough motivation to put references into
    objects … This could change to support lambda reference captures".
  - P5434 also had `bound` on parameters the return may reference. It was modelled on
    `clang::lifetimebound` and is the same idea as yan's `from`. P8110 removed it as "superseded by
    the upcoming memory safety design, which replaces this ad-hoc annotation with a more
    comprehensive lifetime model". Returning a reference to a local stays "erroneous behavior" until
    then (P8110 Details).
- **Aliasing and exclusivity.** Exclusivity belongs to single ownership, not to pointer types, so
  non-exclusive mutable pointers are allowed. Invalidation of a place requires write access to its
  owner. "A non-owning view type" can grant write access without the right to resize (P8118
  Alternatives). Immutable borrows, used for `let` and parameters, are tracked flow-sensitively and
  block mutation through any pointer whose place set may overlap, at "copy-depth" (design README).
  Data races follow Clang `-Wthread-safety`: `guarded` place sets per mutex, `shared` places tracked
  flow-sensitively.
- **Safe and unsafe; incremental adoption.**
  - Unsafe operations are narrow and marked `unsafe`; there is no unsafe sub-language.
  - Two modes, set per file or per function body. Strict marks all unsafe code. Permissive omits the
    keyword for specific C++ interop and migration patterns, and its own spelling must include
    `unsafe` (design README, "Safety modes").
  - Unsafe Carbon is meant to stay maintainable, so migration is C++ → unsafe Carbon → safe Carbon
    (P5914).
- **C++ interop.** Annotations are erased before lowering, so separate compilation and the ABI are
  unchanged. Codegen does not assume non-local aliasing or exclusivity that C++ could break (P8118).
  The model aims to express C++ patterns such as iterator invalidation and shared mutable pointers
  (P5914). Safe reusable libraries are to come from Rust through interop (design README).
- **Stored borrow in source.** P8118 gives no syntax for a place set on a field or signature. The
  only example in the design is the temporal-safety one:
  ```carbon
  var x: buf(i32) = (1, 20, 300);
  var p: i32* = &x[0];     // local pointer: place set inferred
  x.PushBack(4000);        // `invalidate` effect on x's owned data
  Core.Print(*p);          // diagnosed: use of invalidated pointer
  ```
  A struct field `p: i32*` would carry a place set declared in the type definition (alias tracking).
  The syntax is not yet specified.
- **Annotate.** Place sets and safety effects on signatures and type definitions; locals are
  inferred. `const`, `shared`, `guarded`. The concrete syntax and rules come in "follow-up proposals"
  (P8118).
- **Static vs run time.** Temporal, aliasing and race checks are static. Bounds checks and unformed
  state are dynamic.
- **Run-time cost.** Bounds checks. The design adds no RC or GC.
- **Decided vs open.**
  - Decided: the architecture of the hybrid model; the rejection of GC and of Rust's model
    "unchanged" (P5914); the Ante-style three-mode pointer model held as a backup; the effects-only
    model dropped. That model was dropped because precision "degraded sharply across type erasure",
    signatures needed "a large catalog of annotations", and flow facts did not fit overload or `impl`
    selection (P8118 Alternatives).
  - Open: all syntax and detailed rules, plus the soundness principles, which are "not currently
    fleshed out in detail" (design README, Future work). Also open: the mode syntax, the marking of
    permissive imports, and the lifetime of temporaries (values.md).
- **Maturity.** Design stage. Carbon 0.1 cannot ship before the end of 2026 at the soonest, and
  memory safety is part of 0.1 (roadmap). There is no implementation of the model and no formal
  model.
- **Fit.** It is a different design point from yan's. Carbon accepts shared mutable pointers for the
  sake of C++, and yan's 4 forbids them ("two names never share mutable state"). The parts that
  transfer are the local machinery: inferred place sets for locals, explicit sets only at signatures
  and type definitions, and invalidation gated by write access to the owner.

## Assessment for yan

### (a) LLM authoring

Published evidence on borrow-checked code:

- CRUST-Bench (C to safe Rust): share of projects with a "Borrow" error (ownership, borrowing,
  mutability, lifetimes), before → after compiler-guided repair: o3 21→2%, Claude Opus 4 29→3%, o1
  42→9%, GPT-4o 35→20%, Claude 3.7 18→4% (https://arxiv.org/html/2504.15254v3, Table 5). The paper
  says models "struggle to reason precisely about lifetimes, mutability, and type compatibility".
- "Unreliable in Practice?" (2026-08): ownership and lifetime errors are 2,165 of 12,942 Rust compile
  errors (16.7%). Feedback fully fixed 12.9%, partly fixed 53.5% and left 33.6% unfixed. Of all
  ownership and trait-bound errors across languages, 99.9% are in Rust
  (https://arxiv.org/html/2608.00661v1, Tables VI and VIII).
- SafeTrans: guided repair fixed borrow-checker violations at 74.2% on average, above trait errors at
  58.7% (https://arxiv.org/html/2505.10708v2).
- RustAssistant: GPT-4 fix rate about 92% on micro-benchmarks, "fairly consistent across categories"
  including lifetimes (https://arxiv.org/pdf/2308.05177).
- Rust-doctor (EMNLP Findings 2025) builds a dedicated repair dataset for ownership and lifetime
  errors. Base Llama3.1-8B reached 23.91% pass@1 on it
  (https://preview.aclanthology.org/author-page-yu-wang-polytechnic/2025.findings-emnlp.179.pdf).
- Limits: every study pools lifetimes with borrow and move errors, and none isolates struct lifetime
  parameters. No published study was found on LLMs writing Mojo origins, Swift `~Escapable` or
  `@lifetime`, Hylo or Vale.

yan's S1 data (816 yan task runs: 576 hard, 240 gen; 4 Claude models; mined from the run records):

- E414: 0. E406: 0. No other view or escape code appeared.
- No first draft or final file in any arm used `View[`, `MutView[`, `StrView`, a `from` clause, `Ref[`
  or `sub`. The primers do not teach views, and no task needs a stored or returned borrow. S1 therefore
  measured no exposure, not low difficulty.
- Borrow-adjacent codes: E413 2 (Haiku; `tempt_merge_defaults` yag and `escape_first_readable` yag,
  both "an element of a list cannot be moved out", the R1068 rule that a list-element binder is a view)
  and E401 3 (Haiku; `mbpp/475`, `mbpp/674`, `tempt_merge_defaults`, a moved tuple field). Together
  these are 5 of 71 diagnostics, none in a first draft (S1 study).
- Before S1, bench runs `bench/r567/results/hard-2026-11-18` to `-19b` (1,656 yan result files) had
  E413 in 29 files: `safe_title_of` 11, `tempt_merge_defaults` 10, `safe_parse_config` 7,
  `append_copy` 1. All were the same element-move message, with the `.copy()` autofix. E401 was in 17
  files.
- Reading: the only borrow-shaped friction yan has measured comes from its one implicit view (the
  element binder), and repair clears it. A stored-borrow feature would be new surface with no S1 or
  bench task covering it. Measuring it needs new tasks: a tokenizer holding `StrView`s, a parser
  struct over input, and a lending iterator.

Per design, evidence for the effect on authoring:
- Rust or full origins: the only design with published LLM data, and that data shows a persistent
  error class (16.7% of Rust compile errors, a third unfixed by feedback). It adds lifetime names that
  law 10 (Python familiarity) has no counterpart for. The decision log rejected it for exactly this
  reason ("no lifetimes for ... models to get wrong").
- Mojo: origins are mostly inferred at use sites, but they appear in type signatures. No LLM data.
- Swift-style narrow: no names on types; the annotation is one marker on the type plus `from` on
  producers, which yan already has. No LLM data. Inferred: the error surface is "stored where it
  escapes" (E414), the same code models already avoid at 0 hits.
- Hylo remote parts: one field modifier. No data.
- Vale and Perceus: nothing to annotate, so no authoring cost. The cost moves to run time.

### (b) Formal model (formal/)

The model holds the copy-in, copy-out `Sem`, the pointer semantics `Ref` (`inout` as pointer into the
caller's frame, `sink` as transfer), T1 (`Safety.lean:2349`, `t1`), and T2 forward and back
(`T2.lean:3150` `t2`, `T2Back.lean:766` `t2_equiv_typed`) for modules that pass `typeOk` and
`clean`. Views are not modelled yet: RFC 0022 D1 lists views for phases 2 to 4, and the README's next
step is "views with `from`". The closest existing gap: a closure that captures by reference and is
passed on (`Arg.clos`) is "still not clean: the reference semantics does not yet hold its captures in
the caller's locations" (README). That is a stored borrow in miniature.

- Keep: add `View` values as (root place, range) in `Ref`, and as a copied segment with write-back for
  `MutView` in `Sem`. A view returned `from p` outlives the callee frame, so `Sem` needs a write-back
  deferred to the result's last use, not to call end. T2's invariant gains "no write to a source while
  a view from it is live", which the exclusivity check (4.3) already gives. Estimate: comparable to the
  closure step, roughly 1.5k to 3k Lean lines on top of 10.1k today.
- Narrow (second-class record with view fields): records whose values hold places. The `Arg.clos` gap
  above has to be closed first, since it is the same problem. The T2 statement stays the same:
  second-class values never escape the frame that owns their sources, so copy-in, copy-out with
  deferred write-back still models them. Estimate: plus 1k to 2k lines beyond keep.
- Full (origin parameters, first-class stored borrows in escaping containers): copy-in, copy-out no
  longer models a `MutView` stored in a returned structure, so T2 as stated stops being the right
  theorem. A proof needs provenance in the style of Oxide or a lifetime logic in the style of RustBelt
  (Iris and Coq). Estimate: a new proof architecture, at least the current model again, and well beyond
  the phase plan of RFC 0022.
- Vale: adds generations to the store, so the theorem becomes "a dangling access faults (panic kind)",
  not "no dangling". T2 must allow a new panic. Estimate: moderate, but it changes the safety claim.
- Perceus: already rejected (26), so it is not modelled.

### (c) Compiler complexity

Where the rules live today:
- E414 and E406 in Yan Agent elaboration: `crates/yan-elab/src/lower/borrows.rs` (125 lines, which
  local borrows from what), `lower/calls.rs:591-697` (`view_escape`, `method_escape`),
  `lower/args.rs:305-322` (guards), `lib.rs:695-704` (`View[T]` elaborated as a list).
- Core checker: `crates/yan-check/src/own.rs` (481 lines, including projection views for R1068) and
  `bad_captures` for E406 in `crates/yan-check/src/lib.rs`.
- `from` clause: parsers (`yan-yag`, `yan-yn`, `yan-core`), `yan-core` AST, printer and hash,
  `yan-hir/src/raise.rs`, `yan-ide`, `yan-cli/src/semver.rs`. About 20 files carry it.
- Run time: `crates/yan-interp/src/sync.rs:78`, a dynamic net for a `Ref` used after its arena drops.
- Native: no view lowering outside FFI (`yan-mir/src/ffi.rs`; RFC 0088).
- Constraints: CLAUDE.md practice 5 (no new code in `yan-elab/src/lower.rs`, `yan-hir/src/raise.rs`,
  `yan-mir/src/lower.rs`; new lowering goes in a new module) and practice 12 (sources computed once
  and shared).

Estimates (lines of Rust, excluding tests, labelled estimates):
- Keep, enforced: compute "second-class plus source set" once per value as a type-level fact, in
  `yan-check` over `yan-flow`, and have elaboration consume it instead of name tracking. This closes
  the probe's gaps. Estimate: 0.8k to 1.5k.
- Narrow: keep, plus a declaration-level marker or inference that a record or sum with a view field
  is second-class (yag `class`, yn `type`, Core), source sets through construction, field projection
  and `match`, `from` on functions returning such records, conditional second-class for generic
  `Option[T]`/`List[T]` (Swift `Box` style), and closures returned `from`. Touches the three parsers
  and printers only if a marker is written. Estimate: 1.5k to 3k beyond keep-enforced.
- Full: origin parameters in the type grammar of all three surfaces, canonical printing, raise, hash,
  semver; region variables through generics and monomorphisation; variance and subtyping of origins;
  a region solver over the CFG (NLL-like) replacing the per-statement and last-use rules of 4.3 and
  4.5; diagnostics that explain region conflicts. Estimate: 8k to 20k, the largest single front-end
  feature in the tree.
- Vale-style checked stored views: a generation word per heap allocation in `yan-rt`, a check on each
  stored-view dereference in `yan-mir` and `yan-interp`, and a new panic kind. Estimate: 1k to 2k. It
  conflicts with law 5 (nothing implicit at run time) unless spelled explicitly.

### Carbon, assessed for yan

- **(a) LLM authoring.** No published data: Carbon has no shipped compiler for this model and almost
  no corpus. P8118's own rationale names AI-generated code as a reason for compile-time checks. The
  annotation load is the open question. Carbon dropped its effects-only model because signatures grew
  "a large catalog of annotations" and "reproduc[ed] much of a function's body in its signature"
  (P8118). The hybrid still has place sets and `invalidate`, `shared` and `guarded` effects on
  signatures. Inferred: that is more signature text than Swift's `@lifetime`, and close to Mojo's
  `origin_of` on signatures. S1 has nothing on it, as for every other design (0 E414, 0 E406, no view
  use).
- **(b) Lean model.** Carbon has no formal model, and its soundness principles are unwritten (design
  README). For yan, the transferable part (sources as place sets, inferred for locals) is the source
  set that "keep" and "narrow" already need in `Ref`, so it adds no new theorem. Carbon's defining
  choice, non-exclusive mutable pointers, removes the premise of T2 (copy-in, copy-out equals
  pointers because nothing aliases). Taking it would replace T2 with an invalidation-safety theorem
  over a store with aliasing. Estimate: a new proof architecture, larger than "full", since no
  published calculus exists to follow.
- **(c) Compiler.** Place sets with flow-sensitive inference map onto `yan-flow` (one dataflow over
  bindings and places, RFC 0054) plus a per-value source set in `yan-check`. That is the same
  structure as "keep, enforced" (estimate 0.8k to 1.5k lines, already counted). Declared place sets
  on record fields and signatures would add surface syntax in three parsers and printers, raise and
  hash, like `from` today (about 20 files). Estimate: 2k to 4k lines beyond keep-enforced for a
  narrow-like form with declared field sets; 10k to 25k for the full Carbon model with `invalidate`
  effects, shared mutable pointers and `const` capabilities.

What yan could adopt:
1. Sources as place sets computed by flow, declared only at boundaries (`from` on returns, and on
   record fields if "narrow" is chosen). This is P8118's split between local inference and
   signatures and type definitions, and it matches law 6 (local reasoning).
2. The four-component framing of temporal safety (allocation, pointer capturing an address,
   invalidating operation, use) as the test plan for #2444 and for native view lowering. Each
   component maps to a yan check: owner, view source, exclusive (`inout`) access to the source
   (4.3), use after it (E414 or E402).
3. Invalidation gated by write access to the owner, and a view as "write without resize". yan
   already has both (`inout` exclusivity, `MutView`). Carbon is independent evidence that the split
   is the useful one.
4. Erasure of safety facts before lowering. yan does this already: ownership facts are recomputed,
   never stored (4.2).

What yan should reject, and why:
1. Non-exclusive mutable pointers. They contradict 4's "two names never share mutable state", break
   T2's premise, and exist in Carbon only for C++ migration, which yan does not need.
2. Permissive mode by file or function. Law 2 confines `unsafe` to std and `ffi` modules, and
   Carbon's permissive mode exists for unannotated C++.
3. A large catalog of effect annotations on signatures. Carbon's own record (P8118) is that it did
   not scale across generics, and yan's generics are monomorphised but still checked from signatures
   (law 6).
4. "Erroneous behavior" (diagnosed at run time, not UB) as the fallback for returning a reference to
   a local (P8110). yan's law 2 requires a compile-time rejection; that is what E414 is.

Bearing on the options and on #2444:
- Keep: Carbon's `ref` is second-class and kept out of fields for lack of motivation (P5434), the
  same call as yan's. Carbon reopened it only to allow lambda captures by reference.
- Keep, fully enforced (#2444): Carbon's model is a direct template for the fix. Give every view
  value a source set computed once by flow analysis, not by name. An owned local coerced to a view
  has source `{that local}`; a record built with a view field takes the union of its fields'
  sources; a return is legal only when its source set ⊆ the `from` parameters. Both probe cases
  (return of `xs` as `View`, `Tok(text=xs)`) then fail with E414 without new syntax.
- Narrow: place sets declared in type definitions are the mechanism a narrow record would use. In
  Carbon those types can escape (pointers are first-class), so adopting the mechanism does not commit
  yan to escape.
- Full: Carbon is evidence that a large project removed its `from`-equivalent (`bound`) as "ad hoc"
  in favour of a full alias model. That model is unshipped and unproven, and its motivation (C++
  shared mutable pointers) does not apply to yan.

## Comparison

| design | stored borrow in source | annotation burden | static / run time | run-time cost | maturity | LLM evidence |
|---|---|---|---|---|---|---|
| Rust | `struct E<'a> { part: &'a str }` | named lifetime on type and uses; elision for fns | static | none | shipped (1.0) | Borrow class 18-42% of projects pre-repair (CRUST); 16.7% of errors, 33.6% unfixed (2608.00661) |
| Mojo | `struct Span[..., origin: Origin[mut=mut]]` | origin param on type; mostly inferred at use | static, with unsafe escape hatches | none | shipped (1.0, 2026-08) | none found |
| Hylo | `var part: remote inout Int` | field modifier; no lifetimes | static (IR abstract interpretation) | none | research; remote parts a 2022 note | none found |
| Swift | `struct S: ~Escapable { var s: Span<T> }` | `~Escapable` on type; `@lifetime` on producers, defaults | static; bounds checks on Span | bounds checks | SE-0446/0447 in 6.2; `@lifetime` experimental | none found |
| Vale | any struct holds `&T`; `struct Ship<x'>` with regions | none for safety | run time (generation check) | +10.84% unoptimised | research (0.2, 2022) | none found |
| Perceus | store = `dup` | none | RC at run time | RC ops; atomics 5-59% if always on | Koka research; Roc pre-0.1 | none found |
| Carbon (P8118) | `T*` field with a place set in the type definition (syntax not yet specified); `ref` banned in fields | place sets and effects on signatures and type definitions; locals inferred | temporal and race checks static; bounds at run time | bounds checks | design only; 0.1 not before end of 2026 | none (no corpus) |
| yan today | none; record with view legal only as second-class (4.5) | `from` on returns | static (partly enforced, see probe) | none | spec; native view lowering absent | S1: 0 E414, 0 E406, no view use |

## Candidate forms for yan

1. **Keep (status quo).** Views, guards and `Ref` stay second-class, nothing is stored in escaping
   data, and only `from` on returns. Rests on: decision log 26; S1 shows no friction (but also no
   exposure); smallest model step (README's planned "views with `from`"). Open item regardless: the
   probe gaps.
2. **Keep, enforced and specified.** Same rule, but 4.5's "a type containing a view is second-class"
   is spelled out for declared records, sums and generics, and the checker computes source sets once.
   Rests on: the probe; CLAUDE.md practices 12 and 13 (one fact, fail loud). Estimate 0.8k to 1.5k
   lines.
3. **Narrow (Swift `~Escapable` / Hylo remote style).** A record or sum may declare view fields and is
   then second-class, inferred from its fields or marked. Its sources are inferred at construction and
   named by `from` when returned (`def tok(s: StrView) -> Tok from s`). Conditional second-class for
   generics. Closures may be returned `from` their captured views. There are no lifetime names, and
   one source set per value is the union of its fields' sources. Rests on: Swift shipped the same split
   (SE-0446) and kept lifetimes off types (pitch #3); Hylo's remote parts reach the same point from
   MVS; it covers tokenizers, parser cursors and lending adapters, which today need index pairs. Cost:
   it loses per-field sources (a record of two views from `a` and `b` keeps both borrowed), a limit
   the Swift text resolves the same way (all constraints apply). Estimate 1.5k to 3k lines beyond
   option 2; formal plus 1k to 2k Lean beyond keep.
4. **Full (origin or lifetime parameters, Mojo/Rust style).** `type Tok[o] = { text: StrView[o] }`,
   values storable in escaping containers bounded by `o`. Rests on: maximum expressiveness (self-
   borrowing caches, graph indices over a shared buffer); the Rust and Mojo precedent. Against it: the
   decision log's stated reason, the published LLM error data, law 10, and a new proof architecture
   for T2. Estimate 8k to 20k lines.
5. **Run-time-checked stored views (Vale style), side option.** A stored view carries a generation of
   its source, checked on use, with a panic on a stale one. No annotations. Against it: law 5 (no
   implicit run-time cost) unless written explicitly, and T2 gains a panic outcome. yan's existing
   alternative for the same need is an owned `Share` alias (`Rc`/`Arc`, 4.2) or an arena `Ref` (4.7).

Not proposed: Perceus RC, which is already rejected (26), with `Share` covering the opt-in case.

## Recommendation and reasons

| option | decision | reason |
|---|---|---|
| 1. keep as is | no | the rule is not enforced (#2444) and views are copies (#2446) |
| 2. keep, enforced and specified | yes, now | closes the soundness gap before native views make it a dangling pointer; estimate 0.8k to 1.5k Rust lines; no new syntax |
| 3. narrow (second-class records, sums, closures with view fields) | yes, by RFC (#2445) | 4.5 already says it in one sentence; Swift shipped the same split; covers tokenizer, parser cursor and lending adapter; estimate 1.5k to 3k lines and 1k to 2k Lean lines beyond option 2 |
| 4. full (origin or lifetime parameters) | no | decision log 26; 16.7% of Rust compile errors are ownership or lifetime errors, a third left unfixed by feedback; law 10; T2 needs a new proof architecture; estimate 8k to 20k lines |
| 5. run-time-checked stored views (Vale) | no | law 5 (no implicit run-time cost); T2 gains a panic; `Share` and arena `Ref` already serve the need explicitly |
| Carbon full model | no | non-exclusive mutable pointers break 4's "two names never share mutable state" and T2's premise; exists for C++ migration; unshipped |

Carbon verdict: Carbon P8118 reaches yan's position from the other side. Its `ref` is already
second-class and banned from fields, and it tracks pointer sources as place sets inferred inside a
function and declared only at signatures and type definitions. yan should adopt that mechanism as the
implementation of 4.5 (#2444, #2445) and use its four-component framing of temporal safety
(allocation, address capture, invalidating operation, use) as the test plan. yan should not adopt
shared mutable pointers, a permissive mode, effect annotations on signatures, or run-time
"erroneous behavior" for a returned local; each contradicts a yan law, and Carbon has them for C++
interop, which yan does not need. Carbon removed its `from`-like `bound` in favour of a fuller model
that is unshipped and unproven, so it is no evidence against yan's `from`.

Language change: #2445 (RFC to write; rows land in its spec PR with cases). No spec change in this study.

## Follow-ups

- #2444: E414 by per-value source sets (soundness, M1).
- #2445: RFC, records, sums and closures that hold views.
- #2446: native zero-copy `View`, `StrView`, `MutView`; then views with `from` in `formal/`.
- #2447: interpreter copies `let` list arguments (quadratic).
- #2448: machine backend `io.read_all`.
- #2449: `xs[i].append(v)` copies the inner list.
- #2450: authoring tasks and primer section that exercise views.
- #2308 (existing): `Ref.get` copies its target.

## Evidence still missing

- Authoring data on any view form: S1 had no task that needs one (#2450). Non-Claude models.
- Benchmarks with real views (#2446), to confirm A/B falls toward 1.
- A count of places in selfhost and examples where index pairs stand in for stored views.

## Limits

- One host (4 vCPU cloud container), one input per program, Cranelift only for executables; the
  interpreter and machine figures are partial (see `bench/s5/README.md`).
- Size estimates for the compiler and Lean model are estimates from reading the code, not spikes.
- No published LLM study isolates struct lifetime parameters; Mojo, Swift, Hylo, Vale and Carbon have
  no LLM data at all.
