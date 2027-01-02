# RFCs
An RFC is one batch of spec decisions: what needs one, and the pipeline, are in
[CONTRIBUTING](../CONTRIBUTING.md#what-needs-an-rfc). Research behind an RFC is listed in
[docs/research](../docs/research/README.md). Decisions made before 2026-11-01 have no RFC file; the
research index links their studies and rows.
## Case with row
Lead decision 2026-11-16 (#1025): the 2026-11-12 spec freeze is lifted. Every new row lands with its
conformance case in the same PR set.
## Writing one
1. Copy `0000-template.md` to `NNNN-slug.md`, with the next free number from the index below, and open
   a draft PR. If another PR takes the number first, renumber on rebase.
2. Label each proposed decision D1, D2, and so on. Never write an R number or a diagnostic code into a
   draft.
3. The lead decides each item. Record each answer and its date in the file.
4. In the same PR, take row numbers from `uv run python tools/rows.py next N`, add the accepted items
   to `spec/rows.toml`, edit the spec sections, and run `tools/rows.py render` and `check`. New codes
   take the next free code in their section 25 family.
5. Set the status (accepted, rejected, deferred) and merge. Rejected and deferred RFCs are merged too.
## Index
| RFC | Title | Status | Rows |
| --- | --- | --- | --- |
| [0001](0001-yan-meta.md) | Yan Meta, the third surface | accepted | R516 to R535 |
| [0002](0002-niche-surfaces.md) | Niche surfaces | accepted | R536 to R550 |
| [0003](0003-core-gaps-from-surfaces.md) | Yan gaps found by the surface study | accepted | R551 to R557 |
| [0004](0004-architecture.md) | Architecture for one core and many surfaces | accepted | R558 to R565 |
| [0005](0005-std-json.md) | std.json | accepted | R569 to R575 |
| [0006](0006-engine-layering.md) | Where niche surface engines sit | accepted | R576 |
| [0007](0007-std-encoding.md) | std.encoding and `bytes` | accepted | R579 to R585 |
| [0008](0008-std-path.md) | std.path | accepted | R587 to R592 |
| [0009](0009-std-time.md) | std.time | accepted | R593 to R604 |
| [0010](0010-exact-solver.md) | Exact integer solver and guard-aware matches | accepted | R605, R606 |
| [0011](0011-proof-and-test-power.md) | Proof and test power | accepted | R607 to R609 |
| [0012](0012-header-facts.md) | New facts in the header | accepted | R610 to R612 |
| [0013](0013-numerics.md) | Numerics: accuracy lint, reverse mode, sparse index equations | accepted | R613 to R615 |
| [0014](0014-agent-loop.md) | The reference agent loop | accepted | R616 to R621 |
| [0015](0015-zero-cost-guarantees.md) | Guaranteed zero-cost abstractions | accepted | R622 to R624 |
| [0016](0016-data-engines.md) | Data engines | accepted | R625 to R628 |
| [0017](0017-std-algorithms.md) | std algorithms | accepted | R629 to R632 |
| [0018](0018-session-protocols.md) | Session protocols | accepted | R633, R634 |
| [0019](0019-std-system-modules.md) | std.bits, std.rand, std.env, std.log, std.proc and std.cli | accepted | R681 to R695 |
| [0020](0020-packaging-and-ecosystem.md) | Packaging and ecosystem | accepted | R635 to R647 |
| [0022](0022-formal-core.md) | A formal model of the core in Lean 4 | accepted (D1, D3, D4); D2 open | R680, R764, R765 |
| [0026](0026-security-model.md) | Security model: unforgeable handlers, unconfined capabilities, agent confinement | accepted | R672 to R677 |
| [0024](0024-learnability.md) | Learnability for Python and TypeScript developers | accepted | R655 to R664 |
| [0027](0027-loop-invariants.md) | Inferred loop invariants for the bounds solver | accepted | R760 to R763 |
| [0021](0021-error-messages.md) | Error messages: E545, E017 for unsupported constructs, line format, near names | accepted | R648 to R651 |
| [0023](0023-yan-review.md) | `yan review`, a report for agent PRs | accepted | R665 to R671 |
| [0028](0028-drops-and-yan-opt.md) | Ownership facts, drop elaboration and the `yan-opt` contract | accepted | R769 to R773 |
| [0029](0029-yan-meta.md) | Yan Meta, the lab and canary surface | accepted | R776 to R786 |
| [0030](0030-nested-optionals.md) | Nested optionals keep two levels | accepted | R793 to R795 |
| [0031](0031-forum-batch.md) | Numeric panic operands, item-level deny, 7-day cool-off, target-typed variants as a non-goal | accepted | R796 to R799 |
| [0032](0032-std-net-and-mem-net.md) | A first `std.net` slice and the `mem_net` test handler | accepted | R789 to R792 |
| [0033](0033-data-profile.md) | The data profile, a typed literal file in place of TOML | accepted | R826 to R829 |
| [0034](0034-spelling-marks.md) | Spelling marks from lowering to raise, so law 1 keeps written choices | accepted | R837 to R843 |
| [0035](0035-sub-item-docs.md) | Docs on parameters, fields, variants, dict entries and tuple positions | accepted | R844 to R849 |
| [0036](0036-more-spelling-marks.md) | More spelling marks so the remaining law 1 cases keep written choices | accepted | R850 to R855 |
| [0037](0037-remaining-spelling-marks.md) | Spelling marks for the last eight law 1 cases: `+` on strings, N36, `range(0, n)`, tuple assignment, `divmod` and `pow`, `**` | accepted | R857 to R861 |
| [0038](0038-t09-spelling-marks.md) | Spelling marks for the four T09 law 1 cases: hoisted declaration, `View`, cli schema, comprehension, `ex`, tuple parentheses | accepted | R863 to R868 |
| [0039](0039-drops-on-the-failing-edge.md) | Drops on the failing edge of `?`: a drop list on the `?` form in optimized Core | accepted | R871 |
| [0040](0040-non-wire-field-diagnostic.md) | Code, span and text of the diagnostic for a `derive(Wire)` field that is not `Wire` | accepted | R872, R873 |
| [0041](0041-typed-json-csv-decode.md) | Typed json and csv over Wire: tags, shapes, errors, csv rules | accepted | R874 to R881 |
| [0042](0042-panic-operand-fields.md) | Panic operand fields the spec names but does not define | accepted | R882 to R885 |
| [0043](0043-native-par-concurrent.md) | Native `par concurrent`: branches and blocking callees as resumable tasks | accepted | none |
| [0044](0044-manifest-and-lock.md) | Package manifest and yan.lock | accepted | R890 to R896 |
| [0045](0045-language-readings.md) | Language readings assumed by the implementation | accepted | R898 to R907 |
| [0046](0046-std-readings.md) | Std readings assumed by the implementation | accepted | R908 to R914 |
| [0047](0047-toolchain-readings.md) | Toolchain readings assumed by the implementation | accepted | R915 to R924 |
| [0048](0048-residual-wrapped-rejections.md) | Residual wrapped rejections from the R567 failure-mix study | accepted | R927 to R929 |
| [0049](0049-positional-args-lenient.md) | Positional arguments in the lenient reader | accepted | R932 |
| [0050](0050-empty-literal-argument-typing.md) | Empty literals in arguments of an optional parameter | accepted | R933 |
| [0051](0051-reflection-and-user-type-functions.md) | Reflection and user type functions | accepted | staged |
| [0052](0052-access-binding-syntax.md) | Binding syntax for `@access` claims: named operands, one region each | accepted | R952 |
| [0053](0053-package-manager-gaps.md) | Package manager gaps after the directory-index resolver | accepted | R943 to R951 |
| [0054](0054-shared-move-drop-analysis.md) | One dataflow move and drop analysis | accepted | R961 to R965 |
| [0055](0055-kernel-access-verification.md) | `@kernel` functions and E274 body verification | accepted | R953 to R955 |
| [0056](0056-actor-runtime.md) | Actor runtime: spawn, handler calls, mailboxes, supervision, native and Remote on `std.sim` | accepted | R956 to R960 |
| [0057](0057-self-hosted-compiler.md) | Self-hosted compiler for 0.1.0; Rust as the frozen stage 0 (replaces R215) | accepted | R966 to R970 |
| [0058](0058-kernel-launch.md) | Launching a `@kernel` function: `gpu.launch`, the grid, whole tiles | accepted | R971 to R973 |
| [0059](0059-actor-send-surface.md) | Actor overflow policies, send-only handles and send failures | accepted | R974 to R977 |
| [0060](0060-actor-supervision-surface.md) | Actor supervision: the surface and what stops an actor | accepted | R978 to R981 |
| [0061](0061-kernel-claim-gaps.md) | `halo` on extern claims, and codes for a malformed `@kernel` | accepted | R982, R983 |
| [0062](0062-serve-package-as-mcp.md) | Serve a package's public functions as MCP tools | accepted | R984 to R986 |
| [0063](0063-remote-on-sim-nodes.md) | `Remote` on `std.sim`: which node code runs on, the `cluster` surface and `sim` faults | accepted | R988, R989 |
| [0064](0064-rc-scope-trim.md) | Trim the release-candidate scope to the polish floor | accepted | R990, R991 |
| [0065](0065-surface-technology-picks.md) | Technology picks for the surfaces: shared reader infrastructure, agent tooling, `std.sim`, niche-surface bases | accepted | R994 to R1001 |
| [0066](0066-trace-diff.md) | Trace diff: `yan replay --diff`, and the trace container it reads | draft | none yet |
| [0067](0067-no-op-review.md) | Semantic no-op certification in `yan review` | draft | none yet |
| [0068](0068-behavioral-semver.md) | Behavioral semver: differential check of changed `pub` items on generated inputs | draft | none yet |
| [0069](0069-upgrade-dossier.md) | Upgrade dossier: `yan update --dossier` reports reached changes, authority gained, divergences and affected tests | draft | none yet |
| [0070](0070-simulation-first-io-tests.md) | Simulation-first I/O tests: `yan test --sim` caches, sweeps and shrinks tests that run under `std.sim` | accepted | R1082, R1083 (D1, D3); the other decisions are open (#1620) |
| [0071](0071-trace-shrink-and-bug-bundles.md) | Trace shrinking and repro bundles: `yan replay --shrink` and `yan bug` minimize and pack a failing recorded run | draft | none yet |
| [0072](0072-proof-carrying-patches.md) | Proof-carrying patches: signed test evidence that `yan review` and `yan test` accept by recomputed verdict key | draft | none yet |
| [0073](0073-agent-session-journal.md) | Agent session journal: `--journal` on `yan mcp` and `yan agent`, a recorded session as an R305 trace | draft | none yet |
| [0074](0074-growth-contracts.md) | Growth contracts: check a cost class by fitting deterministic step counts | draft | none yet |
| [0075](0075-ecosystem-impact-testing.md) | Ecosystem impact testing: rerun only the dependents' tests a release changes | draft | none yet |
| [0076](0076-unsafe-fn.md) | `unsafe fn` in Yan: grammar, calls, `pre` across build modes and `--ub`, not a value | accepted | R1010 to R1017 |
| [0077](0077-ffi-consent.md) | FFI consent enforced at the root: `allow_ffi`, ceiling, resolution | accepted | R1018 to R1020 |
| [0078](0078-closure-capabilities.md) | A closure argument's capabilities must be covered by the callee's `uses` | accepted | R1025 |
| [0079](0079-transitive-ffi-ceiling.md) | Foreign libraries in dependency ceilings by closure, one recomputed foreign set, a package graph for the compiler | accepted | R1031 to R1034 |
| [0080](0080-mutex-guard-access-and-scope.md) | Mutex guard access, early unlock and escapes | accepted | R1035 (D1), R1036 (D2), R1037 (D3) |
| [0081](0081-mutex-try-lock-ownership-and-auto-traits.md) | Mutex try_lock, owned access, auto traits and the wait check | accepted | R1038-R1042 |
| [0082](0082-self-hosted-compiler-design.md) | Self-hosted compiler design: subset, boundaries, trust and gates | accepted | R1043 to R1054 |
| [0083](0083-size-of-and-layout.md) | `size_of`, `align_of`, layout classes, niches and the C boundary | accepted | R1091, R1232 to R1238, R1586, R1592, R1593 |
| [0084](0084-module-and-package-structure.md) | Files, modules, directories and packages | accepted | R1064, R1065, R1067, R1069, R1071, R1074 to R1081, R1133 to R1139 |
| [0085](0085-first-milestone-is-0-1-0.md) | The first milestone is 0.1.0 | accepted | none |
| [0086](0086-native-pool-par.md) | Native pool for plain `par` | accepted | R1072, R1073, R1088 to R1090, R1304, R1305 |
| [0087](0087-moved-from-place-detection.md) | Detecting a use of a moved-from place under `--ub` | accepted | R1092 to R1094 |
| [0088](0088-tree-borrows-check.md) | Tree Borrows check under `--ub` (item 5) | accepted | R1580 |
| [0089](0089-atomic-wait-notify.md) | `Atomic.wait` and `notify`, and the check for UB item 15 | accepted | R1101 to R1103, R1577, R1578 |
| [0090](0090-ub-leak-report-and-store-buffers.md) | Leak report and store-buffer weak memory under `--ub` | accepted | R1098 to R1100, R1104, R1105 |
| [0091](0091-w806-validity-guards.md) | W806 flags a validity guard only when removing it changes the `ex` result | accepted | R1096 |
| [0092](0092-try-on-reified-result.md) | `?` on a reified `Result` value | accepted | R1106, R1107 |
| [0093](0093-wait-on-workers-deadlines-and-variant-paths.md) | `Atomic.wait` on pool workers, native deadline scopes and `Type.Variant()` paths | accepted | R1110, R1111 |
| [0094](0094-chan-constructor-spelling.md) | Channel constructor spelling and the near-miss diagnostic | accepted | R1108 |
| [0095](0095-handler-bound-examples-and-par-for-statements.md) | Handler-bound `ex` lines and `par for` statements | accepted | pending |
| [0096](0096-checked-as-conversion.md) | `checked_as`, the checked integer conversion function | accepted | R1112 |
| [0097](0097-mir-text-format.md) | Canonical MIR text: printer, parser, validator | accepted | R1113 to R1121, R1326 to R1328 |
| [0098](0098-failable-integer-conversion-and-trunc-as.md) | The failable integer conversion and the meaning of `trunc_as` | accepted | R1122, R1123 |
| [0099](0099-with-tail-value.md) | The tail value of `with` and `unsafe` blocks, and diverging branches of a conditional | accepted | R1131 (D1), R1132 (D2) |
| [0100](0100-yan-x-and-toolchain.md) | `yan x` tool entry points and `yan toolchain` at M1 | accepted | R1140, R1141 |
| [0101](0101-output-only-capability-marker.md) | The `@output_only` capability marker | accepted | R1148, R1149 |
| [0102](0102-replay-live-capability-handles.md) | `replay(..., live:)` names capability handles | accepted | R1150 |
| [0103](0103-field-visibility-and-reflected-access.md) | Field visibility and reflected field access | accepted | R1151, R1152, R1159 to R1165, R1168 to R1172 |
| [0104](0104-attribute-functions-and-declinfo.md) | Attribute functions, `DeclInfo` and `Decl` | accepted | R1153 to R1158, R1166, R1167, R1174 |
| [0105](0105-module-reflection.md) | Module reflection: `info(module)`, `Module` and `ModuleInfo` | accepted | R1175 to R1177, R1187 |
| [0106](0106-derived-bodies.md) | The `derived` body of a trait | accepted | D1 R1181, D2 R1182, D3 R1183, D4 R1184, D5 R1185, D6 R1186 |
| [0107](0107-type-parameter-info.md) | `info` of a type parameter | accepted | D1 R1178, D3 R1179, D4 R1180 (code E292); D2 R1191, R1192; D5 R1190 |
| [0108](0108-union-error-in-result-annotation.md) | A union error type in a `Result` annotation | accepted | R1193 to R1195 |
| [0109](0109-direct-call-of-fail-closure.md) | A direct call of a failing closure | accepted | R1199, R1200 |
| [0110](0110-stage0-calls-of-derived-methods.md) | Stage-0 calls of methods from a `derived` block | accepted | R1197, R1198 |
| [0111](0111-attributes-on-methods.md) | Attributes on a method | accepted | R1239, R1240; E295 |
| [0112](0112-supertraits.md) | Supertraits | accepted | R1210 to R1214 |
| [0113](0113-replay-divergence-outside-a-declaring-function.md) | Replay divergence in a function that does not declare it | accepted | R1201, R1202, R1332 |
| [0114](0114-impls-of-generic-types.md) | Impls of a generic type | accepted | R1227 to R1231, E299 (D1 to D4); D5 is R1183, its per-instance check is not built (#5035) |
| [0115](0115-written-impl-conformance.md) | A written impl against its trait: defaults and conformance | accepted | R1215, R1216, R1225, R1226, R1358 |
| [0116](0116-self-as-a-type-expression.md) | `Self` as a type expression | accepted | R1203 (D1), R1204 (D3); D2 has no row |
| [0117](0117-stage-for-over-stage0-sequences.md) | `#for` over a stage-0 sequence | accepted | R1207 to R1209 |
| [0118](0118-nat-parameters-in-reflection.md) | `Nat` parameters in reflection and kind mismatches | accepted | R1218, R1219, R1220 |
| [0119](0119-writing-a-moved-out-field.md) | Writing a field back after it was moved out | accepted | R1591 |
| [0120](0120-documentation-first.md) | Documentation first: every declaration documentable, one doc index, docs on hover | accepted | R1313 to R1322 (D6, D7, D13 and D14 land with their cases); codes E026, E145, W866; lenient notes N58 to N60 |
| [0121](0121-closure-capture-modes.md) | How a closure captures a `var` | accepted | R1587 (D1 to D3), R1596 (D4) |
| [0122](0122-locked-system-libraries.md) | Locked system libraries: discovery at lock time, soname in the lock, file on the host | accepted | pending |
| [0123](0123-supertraits-and-bounds-of-other-modules.md) | Supertraits and bounds that name a trait of another module; supertraits with type arguments | accepted | R1241, R1242 (D1); R1262, R1263 (D2) |
| [0124](0124-attributes-on-a-method-in-yan-agent.md) | Attributes on a method in Yan Agent | accepted | R1243 |
| [0125](0125-scoped-and-checking-attributes-on-a-method.md) | Scoped and checking attributes on a method: `@expect`, `@deny`, `@forbid`, `@constant_time` | accepted | R1249 to R1252 |
| [0126](0126-traits-with-parameters-and-bounds-with-arguments.md) | Traits with type parameters and bounds with type arguments | accepted | R1245 to R1248 |
| [0127](0127-dyn-trait-values.md) | `dyn Trait` values: explicit `as dyn` coercion, built-in impl, `take self`, `@no_dyn`, bindings, upcasts | accepted | pending |
| [0128](0128-expected-panic-tests.md) | Expected-panic tests: `ex E panics kind`, `test.expect_panic`, one closed list of panic kinds | accepted | R1337, R1338 |
| [0129](0129-byte-streams.md) | Byte streams: `Reader` and `Writer` with the buffer in the interface, handles, linear writers, text on top | accepted | pending |
| [0130](0130-stack-overflow.md) | Stack overflow is a panic of kind `stack`: guard pages and a handler, interpreter check, `@stack_bound` | accepted | none; see 0210 |
| [0131](0131-property-test-generators.md) | Property test generators and the std.test property API | accepted | R1637 to R1640 |
| [0132](0132-platform-tiers-and-target-introspection.md) | Platform tiers and target introspection: the host tier table, `std.meta.target()`, `yan check --all-targets` | accepted | R1684 to R1687 |
| [0133](0133-unused-and-unreachable-lints.md) | Lints for unused imports, items and dependencies, and unreachable code | draft | pending |
| [0136](0136-scoped-and-checking-attributes-on-a-derived-method.md) | Scoped and checking attributes on a method of a `derived` block | accepted | R1256 to R1259 |
| [0137](0137-checking-attributes-on-a-sub.md) | Checking attributes on a `sub` of an impl | accepted | R1260, R1261 |
| [0152](0152-colour-and-glyph-fallback.md) | `--color`, `FORCE_COLOR` and the ASCII fallback | accepted | R1296 |
| [0141](0141-nat-parameter-of-a-function-in-types.md) | A function's `Nat` parameter in its types | accepted | R1270 |
| [0142](0142-info-of-a-std-trait.md) | `info` of a std trait handle | accepted | R1271 |
| [0145](0145-par-callables-and-par-for-in-yan-core.md) | `par` callables and `par for` in Yan Core | accepted | R1291, R1292, R1574, R1575 |
| [0134](0134-variance-of-refinements-and-generics.md) | Variance of refinements and generics: erasure, invariance, `widen()` | accepted | R1264 to R1266 |
| [0135](0135-errno-and-thread-affine-libraries.md) | `@errno`, `@last_error` and thread-affine libraries | accepted | R1267, R1306 to R1309 |
| [0139](0139-global-state.md) | Global state: no mutable globals, a top-level `Lazy` | accepted | R1323 to R1325 |
| [0140](0140-unsafe-justification.md) | Every `unsafe` block says why it is sound | accepted | R1268 |
| [0143](0143-symbols-demangling-and-backtraces.md) | Symbol names, `yan demangle` and the backtrace format | accepted | R1292 to R1294 |
| [0147](0147-prove-level-goals.md) | The goals of the `prove` level | accepted | R1277 |
| [0148](0148-extern-views-across-the-c-boundary.md) | Extern views across the C boundary | accepted | R1280, R1281, R1282; E922 |
| [0144](0144-stage-0-sees-written-impls.md) | Stage 0 sees written impls | accepted | R1272, R1273 |
| [0146](0146-module-type-hides-std-type.md) | a type the module declares hides a std type of the same name | accepted | R1274 |
| [0149](0149-format-types.md) | The rest of the format mini-language: float and radix types, `#`, `z`, `_`, zero fill with groups | accepted | R1297 to R1299 |
| [0153](0153-run-with-type-errors.md) | Run with type errors in development builds | accepted | pending (#2405) |
| [0154](0154-dbg-in-pure-code.md) | `dbg` in any function, including pure ones | accepted | pending (#2405) |
| [0155](0155-dev-loop-latency-and-watch.md) | Dev-loop latency target, watch mode and the default for hot reload | accepted | pending (#2405) |
| [0156](0156-platform-packages.md) | Platform packages: user-written platforms with an entry contract | accepted | pending (#2405) |
| [0151](0151-prove-on-a-function-or-method.md) | `@prove` on a function or method | accepted | R1290 |
| [0150](0150-the-allocator-trait.md) | The Allocator trait and unsafe traits | accepted | R1283 to R1289 |
| [0157](0157-prove-loop-invariants.md) | Loop invariants at the `prove` level | accepted | R1300 |
| [0158](0158-prove-decreases-and-continue-edges.md) | `decreases` and `continue` edges at the `prove` level | accepted | R1301, R1302 |
| [0159](0159-prove-assert-goals.md) | `assert` as a `prove`-level goal | accepted | R1303 |
| [0160](0160-toolchain-aware-resolution.md) | Toolchain-aware `yan add` and `yan update` | accepted | R1295 |
| [0161](0161-trust-root-rotation.md) | Trust root rotation and revocation | draft | none yet |
| [0162](0162-string-escapes.md) | String literal escapes | accepted | R1329 to R1331 |
| [0163](0163-example-verdicts-in-doc-index.md) | Example verdicts in the doc index and the agent view | accepted | R1333, R1334 |
| [0164](0164-lazy-adapters-and-failing-closures.md) | Lazy adapters and failing closures | accepted | R1335 |
| [0165](0165-yan-agent-supertraits.md) | Supertraits in Yan Agent | accepted | R1336 |
| [0166](0166-failing-closures-do-not-escape.md) | A failure outside the type does not escape | accepted | R1339, R1340 |
| [0167](0167-calls-through-a-bound.md) | Calls through a bound | accepted | R1342, R1343 |
| [0168](0168-os-str.md) | OsStr, the platform string, and the `fs` calls that take it | accepted | R1347 to R1350 |
| [0169](0169-float-comparison-and-total-order.md) | Float comparison and the total order | accepted | R1375 to R1379 |
| [0170](0170-ieee-sign-bit-and-canonical-nan.md) | IEEE 754 sign-bit operations, canonical NaN results and the conformance statement | accepted | R1386 to R1390 |
| [0171](0171-float-remainder-and-floor-division.md) | Float remainder and floor division, and integer division by zero | accepted | R1391 to R1395 |
| [0172](0172-ieee-remaining-operations.md) | The remaining IEEE 754 operations: integer conversions, classification, total order, minimum and maximum, bits, hexadecimal conversions, and the empty sum | accepted | rows land with the implementing PRs |
| [0173](0173-review-follow-up-decisions.md) | Follow-ups from the review of the hardening fixes | accepted | R1414 (D1), R1417 (D3), R1419 (D4), R1418 (D5), R1420 (D6); D2 and D7 not yet |
| [0174](0174-records-sums-and-closures-that-hold-views.md) | Records, sums and closures that hold views | accepted | R1415, R1416 |
| [0175](0175-str-index.md) | `StrIndex` and exact string slicing by byte offset | accepted | R1421 to R1423, R1425 to R1430 |
| [0176](0176-security-review-design-decisions.md) | Design follow-ups from the security review | accepted | R1434, R1439 to R1441, R1450, R1452, R1470 |
| [0177](0177-clause-form-needs-a-parameter.md) | Clause form needs a parameter | accepted | R1424 |
| [0178](0178-w806-on-guards-against-failing-checks.md) | W806 on guards against failing checks | accepted | R1431, R1432 |
| [0179](0179-views-stored-through-a-parameter.md) | Views stored through a parameter | accepted | R1433 |
| [0180](0180-parameters-that-pass-sources-through.md) | Parameters that pass sources through | accepted | R1435 |
| [0181](0181-tuples-of-one-type-read-as-lists.md) | Tuples of one type read as lists for `in`, `len` and a non-literal index | accepted | R1437 |
| [0185](0185-w852-tells-the-canonical-nan-from-others.md) | W852 tells the canonical NaN from others | accepted | R1438 |
| [0182](0182-int-and-abs-of-a-bigint.md) | `int` and `abs` of a `bigint` | accepted | R1445 |
| [0183](0183-a-body-may-make-a-frozen-parameter-var.md) | A body may make a frozen parameter `var` | accepted | R1446 |
| [0184](0184-w806-waits-while-the-module-has-errors.md) | W806 waits while the module has errors | accepted | R1447 |
| [0187](0187-one-elaboration-per-package.md) | One elaboration per package | accepted | none |
| [0189](0189-iter-bound-and-used-as-a-list.md) | An iter bound to a name and used as a list is collected | accepted | R1463 |
| [0190](0190-int-where-a-bigint-is-expected.md) | An int where a bigint is expected reads as bigint(x) in Yan Agent | draft | none |
| [0191](0191-places-and-loans.md) | Places and loans | accepted | R1449 (D1, D2), R1448 (D3), R1462 (D4), R1467 (place arguments); each landed with the PR that implements it |
| [0192](0192-pre-and-post-as-core-contracts.md) | pre and post as Core contracts | accepted | R1459 to R1461 (#3518) |
| [0193](0193-pcg64dxsm-splits-by-task-path.md) | Pcg64Dxsm splits by task path | accepted | R1451 |
| [0194](0194-str-of-any-value-by-method.md) | `x.to_str()`, `x.to_string()` and `x.__str__()` read as `str(x)` in Yan Agent | accepted | R1453 |
| [0195](0195-invariant-and-decreases-at-run-time.md) | Invariant and decreases at run time | accepted | R1454 to R1458 |
| [0196](0196-python-names-first-drafts-reach-for.md) | Python names first drafts reach for | accepted | R1464 (D2), R1468 and R1469 (D1) |
| [0197](0197-iter-repeat-with-a-negative-n.md) | `iter.repeat` with a negative `n` | accepted | R1465 |
| [0198](0198-where-an-impl-may-be-written.md) | Where an impl may be written, and labels in another file | accepted | R1474, R1475 |
| [0199](0199-what-a-link-reads.md) | What a link reads, and the errors a build of a file reports | accepted | R1476, R1477 |
| [0200](0200-yan-core-argument-conventions.md) | A Yan Core argument's `inout` matches its parameter's | accepted | R1478 (D1); D2 deferred |
| [0201](0201-no-method-miss-beside-an-unread-module.md) | No method miss beside a module the impl search could not read | accepted | R1480 |
| [0202](0202-freeze-of-the-raw-cell-holders.md) | Freeze of the RawCell holders | accepted | R1481, R1482 |
| [0203](0203-proof-certificates.md) | Proof certificates for check removal | accepted | none yet (slices #4138 to #4143) |
| [0204](0204-skill-budget-per-part.md) | A budget for each part of the yan skill | accepted | R1499 (D1, amends R289) |
| [0205](0205-std-origin-of-std-declared-records.md) | Whose record a std name is in Yan Core | accepted | R1500 (D1, amends R1498) |
| [0206](0206-literal-sized-arrays-keep-their-sizes.md) | A literal-sized array keeps its sizes in Yan Core | accepted | R1501 to R1504 (D1 to D4) |
| [0207](0207-a-callable-parameters-failure-is-its-type.md) | A callable parameter's failure is its type's | accepted | R1505 (D1), R1506 (D2) |
| [0208](0208-comparing-a-type-parameter-needs-eq.md) | Comparing a type parameter needs `Eq` | accepted | R1507 (D1), R1511 (D3); D2 deferred |
| [0209](0209-packed-places-and-generic-fixed-layouts.md) | Packed places at every depth, and generic fixed layouts | accepted | R1508 (D1), R1509 (D2), R1510 (D3) |
| [0210](0210-stack-overflow-is-a-panic.md) | Stack overflow is a panic | accepted | R1512 (D1), R1513 (D2), R1514 (D3), R1515 (D4); D5 deferred |
| [0211](0211-join-point-body-scope.md) | What a join point body binds | accepted | R1516 (D1), R1517 (D2) |
| [0212](0212-contracts-read-and-never-consume.md) | Contracts read and never consume | accepted | R1518 (D1), R1519 (D2) |
| [0213](0213-one-place-twice-in-one-call.md) | One place named twice by one call | accepted | R1520 (D1), R1521 (D2), R1522 (D3) |
| [0214](0214-a-snapshot-is-a-copy.md) | A snapshot is a copy | accepted | R1523 (D1), R1524 (D2) |
| [0215](0215-captured-capabilities-pass-through-parameters.md) | Captured capabilities pass through closure and type parameters | accepted | R1525 (D1), R1526 (D2) |
| [0216](0216-an-inout-parameter-is-handed-back-whole.md) | An `inout` parameter is handed back whole | accepted | R1527 (D1), R1528 (D2), R1529 (D3) |
| [0217](0217-a-hidden-linear-value-stays-in-sight.md) | A hidden `@linear` value stays in sight | accepted | R1530 (D1), R1531 (D2), R1532 (D3) |
| [0218](0218-a-value-that-holds-a-linear-value-is-linear.md) | A value that holds a `@linear` value is linear | accepted | R1533 (D1), R1534 (D2), R1535 (D3) |
| [0219](0219-a-failing-closure-passes-through-parameters.md) | A fail-transparent closure's failure passes through parameters | accepted | R1536 (D1), R1537 (D2) |
| [0220](0220-a-body-leaves-by-ret-fail-or-become.md) | A body leaves by `ret`, `fail` or `become` | accepted | R1538 (D1), R1539 (D2), R1540 (D3) |
| [0221](0221-a-mutview-argument-holds-what-its-callee-stores.md) | A `MutView` argument holds what its callee stores through it | accepted | R1541 (D1), R1542 (D2) |
| [0222](0222-a-raise-with-nowhere-to-go.md) | A raise with nowhere to go | accepted | R1543 (D1), R1544 (D2) |
| [0223](0223-every-match-is-checked-for-coverage.md) | Every `match` is checked for coverage | accepted | R1545 (D1), R1546 (D2), R1547 (D3) |
| [0224](0224-a-fail-raises-its-failure.md) | A `fail` raises its body's failure | accepted | R1548 (D1), R1549 (D2) |
| [0225](0225-a-part-holds-a-closure-only-if-its-type-can.md) | A part holds a closure only if its type can | accepted | R1550 (D1) |
| [0226](0226-a-std-container-holds-the-closures-put-into-it.md) | A std container holds the closures put into it | accepted | R1551 (D1) |
| [0227](0227-an-actors-state-and-reply-are-send.md) | An actor's state and its replies are Send | accepted | R1552 (D1), R1553 (D2) |
| [0228](0228-a-view-has-what-it-lends.md) | A view has the auto traits and capabilities of what it lends | accepted | R1554 (D1) |
| [0229](0229-a-function-types-uses-is-covariant.md) | A function type's `uses` is covariant | accepted | R1555 (D1), R1556 (D2) |
| [0230](0230-a-condition-pattern-and-index-have-their-types.md) | A condition, a pattern and an index have their types | accepted | R1557 (D1), R1558 (D2), R1559 (D3) |
| [0231](0231-a-let-pattern-and-every-index-have-their-types.md) | A `let` pattern and every index have their types | accepted | R1560 (D1), R1561 (D2), R1562 (D3) |
| [0232](0232-a-let-pattern-covers-its-type.md) | A `let` pattern covers its type | accepted | R1563 (D1) |
| [0233](0233-every-match-is-checked-for-coverage.md) | Every `match` is checked for coverage | accepted | R1564 (D1) |
| [0234](0234-a-built-in-type-word-beside-a-modules-own-type.md) | A built-in type word beside a module's own type of its name | accepted | R1565 (D1), R1566 (D2), R1567 (D3), R1568 (D4) |
| [0235](0235-sum-qualified-variants-method-decorators-std-constructors.md) | Sum-qualified variants, method decorators and std constructors print back | accepted | R1569 (D1), R1570 (D2), R1571 (D3) |
| [0236](0236-a-comma-list-in-a-subscript-is-a-tuple.md) | A comma list in a subscript is a tuple | accepted | R1572 (D1), R1573 (D2) |
| [0237](0237-c-calls-on-the-abstract-machine.md) | C calls on the abstract machine | accepted | R1582 |
| [0238](0238-a-value-with-its-own-drop-is-not-copied.md) | A value with its own `Drop` is not copied | accepted | R1583 |
| [0239](0239-owned-c-pointers.md) | `Owned` C pointers | accepted | R1584 |
| [0240](0240-callbacks-from-c.md) | Closures passed to C | accepted | R1585 |
| [0241](0241-where-a-temporary-drops.md) | Where a temporary drops | accepted | R1588 |
| [0242](0242-llvm-release-backend.md) | The LLVM release backend, what RFC 0082 leaves open | accepted | pending |
| [0243](0243-reading-an-extern-static.md) | Reading an extern static | accepted | R1597 |
| [0244](0244-a-contract-has-no-effect.md) | A contract has no effect | accepted | R1600, R1601 |
| [0245](0245-what-a-contract-reaches.md) | What a contract reaches has no effect | accepted | R1602 to R1604 |
| [0246](0246-pointers-and-tasks.md) | What holds a pointer stays in its task, unless its author claims it | accepted | R1605, R1606 |
| [0247](0247-auto-traits-of-type-parameters.md) | What a generic function asks of a type between tasks | accepted | R1607, R1608 |
| [0248](0248-contract-clauses-are-typed.md) | A contract clause is checked as an expression | accepted | R1609, R1610 |
| [0249](0249-binding-the-alloc-handler.md) | Binding a handler of `alloc` | accepted | R1612 to R1615 |
| [0250](0250-one-method-from-two-traits.md) | One method name from two traits | accepted | R1611 |
| [0280](0280-the-value-that-a-dict-holds-changed-in-place.md) | The value that a dict holds, changed in place | accepted | R1715 |
| [0251](0251-the-abort-handler.md) | The abort handler of a freestanding program | accepted | R1617 to R1619, R1645 |
| [0252](0252-shared-state-without-compare-and-swap.md) | Shared state on a CPU without compare-and-swap | accepted | R1623 to R1626 |
| [0253](0253-c-enums.md) | C enums | accepted | R1646 to R1649 |
| [0254](0254-c-libraries.md) | C libraries | accepted | R1654 to R1656 |
| [0255](0255-native-explore-and-ub.md) | `--explore` and `--ub` on native builds | accepted | R1657, R1658 |
| [0256](0256-a-program-without-an-operating-system-on-the-host.md) | A program without an operating system, built for the host | accepted | R1659 |
| [0257](0257-the-greatest-stack-depth.md) | The greatest stack depth of an embedded program | accepted | R1660 |
| [0258](0258-rawcell-and-uninit.md) | `RawCell` and `Uninit` | accepted | R1661 to R1663 |
| [0259](0259-elements-on-demand.md) | The elements of a fused comprehension, on demand | accepted | R1664, R1665 |
| [0260](0260-reuse-of-a-dropped-value.md) | Reuse of a dropped value's blocks | accepted | R1666 |
| [0261](0261-where-a-subscript-runs.md) | Where a subscript runs, and its `pre` | accepted | R1667, R1668 |
| [0262](0262-a-name-for-a-part-is-a-loan.md) | A name for a part of a value is a loan | accepted | R1669, R1670 |
| [0263](0263-pools-and-handles.md) | Pools and handles | accepted | R1671, R1672 |
| [0264](0264-vectors.md) | `Vec[N, S]` and `std.simd` | accepted | R1673, R1674, R1675 |
| [0265](0265-values-between-c-and-an-export.md) | Values between C and an export | accepted | R1676 to R1678 |
| [0279](0279-the-first-carrier-of-std-evented.md) | The first carrier of `std.evented` | accepted | R1707 |
| [0266](0266-what-a-c-host-grants.md) | What a C host grants | accepted | R1679 to R1681 |
| [0267](0267-the-recorded-form-of-a-value.md) | The recorded form of a value | accepted | R1682, R1683 |
| [0268](0268-what-the-check-view-and-fix-flags-print.md) | What three flags of `check`, `view` and `fix` print | accepted | R1688 to R1690 |
| [0269](0269-the-m2a-benchmark-gate.md) | The M2a benchmark gate | accepted | R389 |
| [0270](0270-what-yan-ffi-import-writes.md) | What `yan ffi import` writes | accepted | R1691 to R1696 |
| [0271](0271-the-c-header-of-a-library.md) | The C header that `yan bind` writes | accepted | R1697, R1698 |
| [0272](0272-fewer-steps-to-a-pool-and-a-list.md) | Fewer steps to a pool's values and to a short list | accepted | R1699 |
| [0273](0273-bytes-that-keep-the-buffer-of-a-string.md) | Bytes that keep the buffer of a string | accepted | R1700 |
| [0274](0274-what-a-program-frees-before-it-ends.md) | What a program frees before it ends | accepted | none |
| [0277](0277-release-builds-for-a-profile.md) | Release builds for a profile | accepted | R1703, R1704 |
| [0275](0275-the-pieces-of-a-text-one-by-one.md) | The pieces of a text, one by one | accepted | none |
| [0276](0276-a-list-header-of-32-bytes.md) | A list header of 32 bytes | accepted | none |
