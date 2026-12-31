# 0242: The LLVM release backend, what RFC 0082 leaves open

- Status: accepted
- Research: RFC 0057 D3, RFC 0082 D7 and D8 (lead, 2026-11-17), RFC 0097, `selfhost/s0/llvm/README.md` (the binding spike, #1508), `docs/research/2026-11-19-self-hosting-sizing.md`
- Rows: pending; each lands with the pull request that implements it

## Summary

M2a needs release builds through LLVM (spec 23). How the generator is written is decided: once, in Yan, reading printed MIR, run by `yan build --release` as a subprocess (R1048, R1049). This RFC decides what is left: the LLVM version, how the runtime links, the calling convention, how the facts of R383 reach LLVM, how ThinLTO and profiles run, and how Windows and WebAssembly are reached and tested. It ends with the pull requests and what each waits for.

State on main 600bd7f3, 2026-12-31: `yan build --emit mir` prints the MIR that Cranelift compiles, after the task transform, so the generator never sees `par` or a suspension. The spike builds and links an object from Yan through LLVM's C API on both backends. Over 997 programs native code and the interpreter disagree on none, and native code refuses 42 (difftest on a branch from that commit).

## Decisions

### D1: the generator stays in Yan

1. As decided on 2026-11-17: one generator, in Yan, from the S0 gate on (recommended).
2. A Rust backend now over `inkwell` and a port at S3. It could start before S0 closes. It writes the largest backend twice, and RFC 0082 D8 weighed and refused it for that reason.

Nothing measured since then speaks for the second: the spike was a go, the C calls it missed now work (#2150), and printed MIR exists. S0 (#852) has to close first, which is one pull request here.

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row: R1049 stands

### D2: the LLVM version is rustc's

1. The version `rustc -vV` names, now 22.1.6, changed only together with the Rust toolchain (recommended). LLVM must read the bitcode of `yan-rt` for D3, and Rust's documentation asks for a linker at least as new as every compiler involved, best the same version.
2. 18.1.3, which the spike pins because Ubuntu 24.04 ships it. It cannot read the bitcode of a rustc built on LLVM 22, so release code would call the runtime for every list and string operation.

LLVM comes from its own release archive, pinned by hash in `selfhost/llvm.toml`, which CI checks when it installs it. A move to another version is a pull request of its own, with the full differential run.

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row:

### D3: the runtime takes part in link-time optimization

1. For release builds `yan-rt` is also built as bitcode (`-Clinker-plugin-lto`), and ThinLTO inlines what is small (recommended). One implementation serves every backend.
2. `yan-rt` as object code only. It works from the first day, and is what D3 starts with, but each `list[i]` that goes through the runtime stays a call.
3. The generator writes small runtime operations inline. That is a second implementation of each, against practice 12.

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row:

### D4: calling convention

1. `fastcc` for Yan functions and `musttail` for `become` (recommended). LLVM guarantees a `musttail` call when caller and callee have the same prototype, which R260 already requires. Results past the registers go through the area the caller passes, as MIR states (R1328).
2. `tailcc`. It also allows different prototypes, which Yan never needs, and makes the callee pop its arguments.

`main`, callbacks from C and task entries keep C-convention wrappers, as in Cranelift code.

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row:

### D5: facts for the optimizer come last, and from MIR

R383 lists what the generator must tell LLVM: `noalias`, `nonnull`, ranges, `memory(...)` and the rest. A wrong one is a miscompile that no type check finds.

1. Every program agrees with the interpreter without them first. Then each fact is added on its own, read from the MIR text and never inferred, with a switch that leaves the facts out (recommended). A program that differs with the switch and agrees without it names the fault.
2. All facts from the first version on. A difference then has two possible causes.

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row:

### D6: ThinLTO and profiles run in lld

1. The generator writes one bitcode file with a summary for each Yan module, and the pinned `lld` runs ThinLTO at link time, as a subprocess (R1048) (recommended). The split does not depend on the number of threads, so the output is the same on every machine. A small C shim writes the summary, which LLVM's C API does not.
2. ThinLTO inside the generator through `llvm-c/lto.h`. It puts the link step into the process that R1048 keeps out of it.

`yan build --pgo` uses LLVM's own instrumentation and profile format. `yan.lock` pins the hash of the profile.

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row:

### D7: Windows is `x86_64-pc-windows-gnu` on the UCRT first

1. The MinGW target with the UCRT (recommended). Spec 22.4 names it, `lld` links it from any host, and no Microsoft SDK is needed. The runtime needs its Windows half: files, processes, clocks, threads and loading a library.
2. The MSVC target. Its libraries come with a licence to accept and cannot be shipped, so it follows on demand.

Every `run` case is built on Linux and run under Wine. That shows the code and the runtime work; it does not make Windows a tier 1 target (RFC 0132).

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row:

### D8: WebAssembly is `wasm32-freestanding`

Proposed on #3085: one module of the `core` and `alloc` tiers that imports nothing, judged by the test that #4710 adds to spec 23. The part of `yan-rt` those tiers use is built without `std`. `musttail` needs the tail-call feature of WebAssembly, which this target turns on.

- Decision: with #4710, which waits for the lead's own word because it changes the text of an M2a criterion. Pull requests 17 and 18 wait for it.
- Row:

### D9: the third leg of the differential law

1. `tools.difftest` runs LLVM code beside the interpreter, the checked machine and Cranelift. It reports from the first generator on, and blocks once no program differs or is refused that Cranelift accepts (recommended).
2. It blocks from the first generator on. Then nothing lands until the whole generator is written.

CI then needs the pinned LLVM, which is a workflow change in a pull request of its own.

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row:

## Pull requests

| | Work | Waits for |
| --- | --- | --- |
| 1 | S0 closes (#852): the subset file and its lint (#1507), a build of a 10,000-line program (#1739), the callgrind figure | |
| 2 | Layouts and niches in the MIR text (#2270) | #1523 |
| 3 | The MIR reader in Yan: what it reads, printed again, is the same text over the corpus | 1 |
| 4 | The LLVM package: about 150 C functions, the shim, version 22 | 1 |
| 5 | Generator: functions, numbers, branches, checks, panics; `yan build --release` runs it; the third leg reports | 3, 4 |
| 6 | Generator: memory, atomics, fences | 2, 5 |
| 7 | Generator: runtime calls, closures, `become`, calls to and from C | 5 |
| 8 | Debug information and frame pointers | 5 |
| 9 | Every case agrees, and the third leg blocks | 6, 7 |
| 10 | The facts of R383 | 9 |
| 11 | ThinLTO by default, with the runtime | 9 |
| 12 | `yan build --pgo` | 11 |
| 13 | The runtime on Windows | |
| 14 | The Windows target, under Wine | 9, 13 |
| 15 | The `wasm32` layout entry and `--target` (#4697) | |
| 16 | The `core` and `alloc` tiers apart from `std` (#3083) | |
| 17 | The runtime of those tiers without `std` | 16, #4710 |
| 18 | The `wasm32-freestanding` target and its test | 9, 15, 17 |

The longest chain is 1, 3, 5, 6, 9, 11, 12: seven. Beside it, 2, 4, 7, 8, 13, 15 and 16 can run at the same time as something else, so three sessions can work at once and a fourth would mostly wait. Speed against Rust (R389) can be measured from 11 on.

Size: the sizing study estimates 6,000 to 10,000 lines of Yan for 3 to 12. Cranelift's backend, which does the same translation, is 5,800 lines of Rust.

## Spec changes

22.2 and 22.4 (the version rule, bitcode of the runtime, ThinLTO in lld), 18.1 (`--pgo`), 24 (the third leg). Rows and cases land with the pull request that implements each.
