# Completeness gap audit: what mature languages define that Yan does not

Measured on main at `57ec14a`, 2026-11-30. Decided the same day under the lead's standing instruction of
2026-11-30 (take the most long-term, correct, evidence-based option now, without waiting). No rows: each
decision lands as rows in its own RFC or spec PR, which the lead merges. Issues: #2196 to #2234 (38 gaps),
tracker #2235.

## Question and method

Which areas does a complete, mature language define that Yan has not specified, decided, built or tracked?

Twenty-two areas were checked against Rust, Go, Swift, Kotlin, Zig, OCaml, Haskell, Elixir, Julia, Python
and TypeScript: diagnostics; debugging and profiling; build, packages and supply chain; editions and
stability; testing; formatter, linter, language server and refactoring; REPL and notebooks; strings and
Unicode; numerics; time and locale; I/O, filesystem and networking; async and concurrency; FFI, wasm and
cross-compilation; reflection and metaprogramming; serialization; logging and observability; std breadth;
memory model, unsafe and UB; security model; internationalisation and accessibility of tools; error
handling; LLM authorship; governance and spec process. Added during the audit: platform tiers, process
lifecycle, global state, stack overflow, variance, internal compiler errors.

Sources read: every spec section (`spec/01` to `spec/26`), `spec/rows.toml`, RFCs 0001 to 0118, the studies
in `docs/studies/` and `docs/research/`, `docs/guides/known-gaps.md`, the crates (`yan-cli`, `yan-std`,
`yan-rt`, `yan-cg-cranelift`, `yan-lsp`), the 308 open issues and an issue search for each gap. A gap
counts only when nothing in the spec, an RFC, a study or an issue (open or closed) covers it. The
highest-impact findings (stack overflow, target introspection, Reader and Writer, the paths and bytes
contradictions, the mangling claim) were rechecked by hand against the spec text.

Doc comments, hover and generated docs are out of scope: the documentability review covers them. Two
findings touch it and are noted only: an unsafe-code guide (#2213) and docs for models per edition
(llms.txt, a 0BSD corpus; #2219, #869).

## The five most important gaps

1. **Byte streams (#2199).** `Reader` and `Writer` are named in 17 and never defined, and `proc.spawn`,
   most of `net`, TLS, compression, binary stdio and streaming decode all wait on them. Decided: one RFC
   for completion-shaped `Reader[E]` and `Writer[E]` over views, buffer in the interface (Zig's 2025
   design), cancellation reporting bytes transferred, in-memory handlers for tests.
2. **M1 test tools (#2196, #2197).** R378 makes property tests, fuzzing, coverage and the interpreter
   debugger M1, but none is built and no issue tracked them, and no test can assert that code panics.
   Decided: build them in M1, property tests with Hypothesis-style shrinking first; add
   `ex f(0) panics <kind>` run in a child machine, with panics staying abort-only.
3. **Targets (#2203, #2202).** No code can ask which OS or CPU it is built for, and "supported target"
   and "tier 1" are undefined for hosts. Decided: a stage-0 `std.meta.target()` read by `comptime if`
   (Zig model) with `yan check --all-targets`; a tier table with OS and libc floors.
4. **Stack overflow (#2204).** It is neither UB nor a panic, and native code has no guard handler.
   Decided: guard pages and an alternate-stack handler; overflow is panic kind `stack`.
5. **Variance of refinements and unions (#2209).** Whether `list[Pos]` is a `list[int]` is unspecified, a
   soundness question. Decided: refined-to-base is implicit, generics are invariant, `widen()` is the
   explicit zero-cost conversion.

## Where Yan already matches or leads

Most areas are specified to a depth few languages reach; the audit found decisions missing at the edges,
not missing foundations.

- **Diagnostics:** one record with JSON, SARIF, LSP, line and prose renderings, verified fixes, never
  reused codes, localized messages (18.2, R290 to R299, R648 to R651).
- **Concurrency:** no function colouring, structured `par`, cancellation and deadlines, shields, bounded
  channels, actors with supervision, session types, DRF-SC, deadlock panics (6, 9).
- **Memory model and UB:** RC11 atomics, Tree Borrows, PNVI-ae-udi provenance, a closed list of 16 UB
  items, a safety contract, leaks safe with a report (6.2 to 6.8).
- **Text and numbers:** UTF-8 strings without integer indexing, pinned Unicode, UTS 39 confusables,
  Trojan Source rejection, linear-time regex; checked overflow in every build mode, strict IEEE,
  correctly rounded libm (3, 11, 17).
- **Time:** Temporal-style types and a pinned tzdb (17.5, 7.5).
- **Supply chain:** minimal version selection, no build scripts, reproducible builds, SLSA L3, trusted
  publishing, a witnessed transparency log, OSV advisories with reachability, SBOM (19).
- **Agent authorship:** constrained decoding grammars, typed holes, autofix loop, `pack_context`, an
  evaluation harness with a gate (21).

## All gaps and decisions

Severity: **blocks M1** means an accepted M1 row or M1 std module depends on it; **before 0.1.0** means
the first release should not ship without it; later items are named by the milestone that needs them.
Each issue holds the evidence (file and line), prior art and the full decision.

| Issue | Gap | Severity | Milestone | Decision (first point; full text in the issue) |
| --- | --- | --- | --- | --- |
| #2196 | interpreter test and debug tools of M1 are unbuilt and untracked (R301 to R309) | blocks M1 (R378 puts them in M1) | M1 | Keep R378: these are M1 deliverables, not M2b. Build in this order, because each reuses the one before: property tests with integrated shrinking over choice sequences (the Hypothesis model; MacIver and Donaldson, ECOOP 2020, show it shrinks without ... |
| #2197 | a test cannot assert that code panics (no should_panic equivalent) | blocks M1 testing story (contracts cannot be tested) | M1 | Add an `ex` form `ex f(0) panics contract` and `test.expect_panic(kind, fn, message_contains=...)`. |
| #2198 | spec contradictions found by the completeness audit (paths, bytes literals, OTLP, test filter, mangling) | blocks M1 (two touch M1 std: path and bytes) | M1 | Paths: R587 stands (`Path` is UTF-8; deterministic, portable, Go-like). 3.1 is corrected: `OsStr` is the lossless platform string for environment values, arguments and directory entries that are not UTF-8; `fs` gains `OsStr`-taking variants and ... |
| #2203 | no target introspection or target-conditional code (cfg equivalent) | before 0.1.0 (Windows tier 1 and the self-hosted compiler need it) | M2a | A stage-0 value `std.meta.target()` returning a record (os, arch, abi, pointer width, endianness, cpu features, platform bundle), read through the existing `comptime if`, which checks only the taken branch (Zig model: no second preprocessor language). |
| #2204 | stack overflow on hosted targets is unspecified (not UB, not a panic kind, no guard handler) | before 0.1.0 (native code can die silently today) | M2a | Guard pages on the main thread and every thread Yan starts, with a handler on an alternate signal stack. Overflow is a panic of new kind `stack` (abort, status 101, panic record printed), never UB. |
| #2206 | global state is neither allowed nor ruled out | before 0.1.0 | M2a | No mutable globals: recorded as a non-goal in 26. They would bypass capability passing (law: authority flows through parameters) and break replay. |
| #2207 | FFI cannot read errno or GetLastError, and no task can be pinned to an OS thread | before 0.1.0 | M2a | An extern-item marker `@errno` (Windows: `@last_error`) makes the generated wrapper read the error slot in the same native frame as the call and return `fail OsError(code)`; no other code can run between them. |
| #2209 | subtyping and variance of refinement and union types are unspecified | before 0.1.0 (soundness) | M2a | A refined type converts implicitly to its base (erasure is always sound). Base to refined needs the solver or a checked `as`. |
| #2210 | the Allocator trait's methods and contracts are unspecified | before 0.1.0 | M2a | A Zig-style trait over the RFC 0083 `Layout`: `alloc(layout) -> Ptr fail OutOfMemory`, `resize(ptr, old, new) -> bool` (in place only), `remap(ptr, old, new) -> Ptr fail OutOfMemory` (may move), `free(ptr, layout)`. Zero-size requests return a ... |
| #2221 | finding system libraries (pkg-config, sysroot, versions) is unspecified | before 0.1.0 | M2a | Discovery runs at `yan lock`, never at build: the lock records each resolved library path and a content digest. Release builds refuse system discovery and use only locked or bundled libraries, so builds stay reproducible (19.5). |
| #2199 | byte streams Reader and Writer are never defined (blocks proc.spawn, net, tls, compression, streaming decode) | before 0.1.0 (highest std gap) | M2b | One RFC defines `Reader[E]` and `Writer[E]` as traits over `MutView[u8]` and `View[u8]` (9.7), completion-shaped (the call returns how many bytes moved), with the buffer in the interface as 17:120 already says (Zig's 2025 redesign, which removed a ... |
| #2200 | std.fs has no handles, metadata, directories, rename, atomic replace, fsync, locks or walk | before 0.1.0 | M2b | `fs.open(p, mode) -> File`, a capability-rooted handle implementing `Reader`/`Writer` with `seek`, `sync` and `metadata`. Typed `FsReason` (NotFound, PermissionDenied, AlreadyExists, NotADirectory, IsADirectory, NotEmpty, NotUnicode, Io), replacing the string. |
| #2205 | process lifecycle and environment (exit, flush on panic, EPIPE, signals API, non-UTF-8 args, cwd, isatty) | before 0.1.0 | M2b | `proc.exit(code)` cancels the root scope with that code, so drops and drain run by the ordinary cancel path (9.4); no destructor-skipping exit. |
| #2211 | symbol mangling, native debug info and the backtrace format are unspecified | before 0.1.0 | M2b | Mangling: `_Y` + version + module path + item name + an item-hash prefix, Punycode for non-ASCII. The hash makes symbols stable and unique without encoding generic arguments textually (Yan already has content identity). `yan demangle` ships with it. |
| #2212 | no lints for unused imports, unused private items, unreachable code or unused dependencies | before 0.1.0 (also cuts agent context tokens) | M2b | Warnings, not errors, so exploratory edits still build: unused import, unused private item, unreachable code, unused dependency. Each has an `auto` delete fix verified as R292 requires. |
| #2213 | unsafe blocks need no written justification, and there is no unsafe guide | before 0.1.0 | M2b | Every `unsafe` block and `unsafe impl` carries a `safety:` doc line naming the 6.8 obligations it discharges; a lint (error in std, warning elsewhere) enforces it and `yan audit` prints it. |
| #2216 | no registry policy for name disputes, takeovers, malicious marks or account recovery | before the registry opens | M2b | A registry policy RFC: names are first come; disputes only for trademark or impersonation; abandoned-package transfer after documented contact attempts and a public 30-day notice in the log (PEP 541 model). |
| #2215 | no rotation or revocation plan for the log key, witnesses and release signing | before the registry opens | M2b | Adopt TUF-style root metadata: the toolchain pins a versioned root that names the current and next log keys; rotation is a signed root update, threshold-signed. An emergency override in `.yan/config.yag` is allowed as a security fix (permitted ... |
| #2218 | dependency resolution ignores the toolchain requirement, and a project cannot pin a toolchain | before 0.1.0 | M2b | Resolution skips versions whose `yan` requirement exceeds the root's and says which it skipped (Cargo 1.84 behaviour). |
| #2222 | networking stops at string-addressed TCP (no typed addresses, Unix sockets, socket options, HTTP API) | before 0.1.0 | M2b | Typed `IpAddr`, `SocketAddr` and `IpNet` in core (value types, Go `netip` design: comparable, no allocation). `unix_connect`/`unix_listen` under `net.only(paths=...)`. Socket options as typed builder methods. |
| #2223 | no URL, percent-encoding or UUID in std | before 0.1.0 | M2b | `std.url`: WHATWG URL parsing (the standard browsers and Rust use, not RFC 3986 alone), IDNA, a query builder, `Wire`. No capability needed. |
| #2224 | typed log fields, metric labels and units, trace context and propagation | before 0.1.0 | M2b | Log and span fields are typed values (`Wire`), not strings. Metric instruments carry attributes and units (OpenTelemetry data model), with explicit histogram boundaries and a `fake_metrics` capture handler. |
| #2225 | std.crypto is one table line (algorithms, keys, AEAD nonces, signatures, password hashing) | before 0.1.0 | M2b | Hashes SHA-256/512, SHA-3, BLAKE3; HMAC; HKDF; AEAD XChaCha20-Poly1305 (random nonces are safe at its 192-bit size, so the API takes no nonce by default) and AES-256-GCM-SIV; Ed25519 sign and verify; X25519; ECDSA P-256 and RSA-PSS verify only; ... |
| #2226 | compression codecs are not named and have no decompression-bomb limit | before 0.1.0 | M2b | First-party gzip/deflate and zstd in std (the two formats HTTP and package archives need); brotli and lz4 in `@yan`. All stream over Reader/Writer with a mandatory output-size limit, as Wire limits do (spec/17:165). |
| #2227 | format types e, g, %, x, b, o are deferred with no issue; bigint API and rationals unspecified | before 0.1.0 | M2b | Implement the deferred format types to Python's format mini-language semantics (the surface already follows it). |
| #2228 | the Wire codec plug-in contract, std.toml rows and streaming decode are unspecified | before 0.1.0 | M2b | The codec interface is a comptime visitor over `std.meta` type info (RFC 0106 derived bodies), so every codec sees one data model, serde-style, and the limits are enforced in the shared layer, not per codec. |
| #2229 | regex flags and Unicode classes, UTF-16 and legacy codecs | before 0.1.0 | M2b | Inline flags `(?i)`, `(?m)`, `(?s)`, `(?x)` as in RE2 and Rust regex. `\w`, `\d`, `\b` are Unicode-aware by default with `(?-u)` for ASCII; `\d` matching non-ASCII digits is the documented choice (Rust's behaviour). Bytes regex over `bytes`. |
| #2230 | leap-second policy is implicit; no Duration rounding; no periodic ticker | before 0.1.0 (small) | M2b | State the policy: Yan time is POSIX time, leap seconds do not exist, no smear (Temporal and Jiff policy). Add `round(unit, mode)` to Duration and the date-time types, Temporal semantics. `clock.ticker(period)` returns a channel, skipping missed ... |
| #2231 | no rule for an internal compiler error (crash output, exit status, servers keep running) | before 0.1.0 | M2b | Catch at the query boundary and emit an I-code diagnostic record in every format (JSON, line, prose, SARIF), so agents can key on the code. It carries the toolchain hash, item hash and query stack and writes `.yan/ice/<hash>.json`; source is ... |
| #2234 | no --color flag, FORCE_COLOR, colour-never-alone rule or ASCII fallback trigger | before 0.1.0 (small) | M2b | `--color=auto\|always\|never`; precedence flag, then NO_COLOR, then FORCE_COLOR, then terminal detection. Colour is never the only signal: severity words and `+`/`-` diff markers always print. ASCII fallback when the locale is not UTF-8 or ... |
| #2232 | language-server navigation and refactoring are undecided (study D1 to D10) and there is no rename | before 0.1.0 | M3 | The study's recommendations D1 to D6, D8 and D9 are accepted as written; D7 was already decided. D10's policy (the lead owns the marketplace publisher account and icon use) is accepted; creating that account stays Antonio's. |
| #2233 | yan repl is listed for M3 with no design and no issue; a Jupyter kernel is not considered | before 0.1.0 | M3 | A session is an in-memory module and each input is an 18.3 patch, so redefining replaces by name and hash and dependants re-check. Test handlers are bound by default; `--real` binds real capabilities within the package ceiling. Commands `:type`, ... |
| #2202 | no host platform tier policy and no minimum OS or libc versions | before 0.1.0 | RC | A spec table of target triple, tier and guarantee. Tier 1: conformance, golden bit-identity (law 7) and release binaries, CI on every PR. Tier 2: builds and a named conformance subset, release binaries. Tier 3: best effort. |
| #2214 | no normative threat model, no list of what capabilities do not protect, no soundness tracking | before 0.1.0 | RC | A new spec section 7.8, Threat model and limits: attacker models, what each capability ceiling guarantees, and the explicit non-protections. |
| #2217 | toolchain numbering before 1.0 contradicts the compatibility promise (spec 20.1 vs RFC 0085) | before 0.1.0 | RC | Toolchain versions are `0.MINOR.PATCH` from 0.1.0, one minor per 12-week train. The compatibility promise of 20.1 applies from 0.1.0 to every later release, whatever the number. |
| #2219 | model performance is not checked after 0.1.0 (no per-release evaluation gate) | before 0.1.0 (defines the release train) | RC | Every release runs a sealed subset of the 21.6 evaluation on at least two model families. pass@1 and tokens per solved task must stay inside a band fixed in advance (law: no criterion moves after seeing results); results are stored with the toolchain hash. |
| #2220 | governance items with nothing tracking them | before 0.1.0 | RC | Agent-doable now: CVEs through GitHub Security Advisories (GitHub is a CNA); SECURITY.md covers the latest release and main; an implementation-defined list in a new spec appendix; the conformance suite is versioned with the spec and tagged per release. |
| #2208 | the wasm target's semantics are unspecified (bundle, threads, WASI p1 vs p2, exports, OOM) | before the wasm target ships | M4 | Target WASI preview 2 (components) for hosted wasm and `wasm32-freestanding` for embedding; skip preview 1 (being superseded). |

## Contradictions inside the spec

Cheap to fix, and two touch M1 std. All in #2198:

- Paths: 3.1 says paths are `OsStr`; std.path (R587) says `Path` is UTF-8. Decided: R587 stands, with
  `OsStr` variants so non-UTF-8 entries stay reachable.
- Bytes literals: 13.1 lists `b"..."`; R579 says there is none. Decided: adopt the literal, which makes
  `show(b)` (R584) parse back.
- Telemetry exporters: 18.7 says std ships OTLP; 17 puts it in `@yan/otel`. Decided: std has the trait,
  JSON-lines and test handlers; OTLP and Perfetto are `@yan/otel`.
- Test filter: 18.1 `--filter` vs R1147 `--only`. Decided: `--only`.
- Mangling: 18.7 says it is specified; it is not (#2211).

## What stays with Antonio

The decisions above are taken. These steps still need him, because they spend money, create accounts or
are legal:

- Forming the legal entity of R361 and writing the succession instruction of R362 (#2220).
- The registry's legal terms (#2216) and the editor marketplace publisher account (#2232, study D10).
- Spending on per-release model evaluation runs (#2219).
- Merging the spec and RFC PRs each decision produces (CLAUDE.md, Changing the spec).

## Order of work

The queue takes them in this order, because each unblocks the next: #2198 (contradictions, M1), #2196 and
#2197 (M1 test tools), #2199 (streams), then #2200, #2205, #2222, #2226, #2228 which depend on it; #2202
then #2203 (tiers, then targets); #2204, #2209, #2206, #2207, #2210 (M2a semantics); the M2b std and
tooling items; #2232 and #2233 in M3; #2208 (wasm) when that target is scheduled.
