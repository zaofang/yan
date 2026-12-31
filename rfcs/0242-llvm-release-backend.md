# 0242: The LLVM release backend, what RFC 0082 leaves open

- Status: accepted
- Research: RFC 0057 D3, RFC 0082 D7 and D8 (lead, 2026-11-17), RFC 0097, the binding spike (#1508, `selfhost/s0/llvm` until #4713), `docs/research/2026-11-19-self-hosting-sizing.md`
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
2. 18.1.3, which the spike pinned because Ubuntu 24.04 ships it. It cannot read the bitcode of a rustc built on LLVM 22, so release code would call the runtime for every list and string operation.

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row:

Where that library comes from was first decided as LLVM's own release archive, pinned by hash, everywhere. #4713 found that the Rust toolchain already holds the library on Linux, so the decision is now in two parts:

- **Development and CI on Linux** use the toolchain's shared library. rustup installs it and checks its hash, so nothing else is downloaded.
- **Releases, and development on other hosts,** use LLVM's own 22.1.6, pinned by hash in `selfhost/llvm/llvm.toml`, as decided first. Pull request 19 adds the hash.

What was run or read on 2026-12-31, for Rust 1.97.1:

- **Hosts.** The packages of 1.97.1 were downloaded, checked against the hashes of the release channel and read. On `x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu`, `libLLVM.so.22.1-rust-1.97.1-stable` exports the same 1,298 functions of the C API and needs no glibc after 2.17, below the 2.28 of RFC 0132. On `aarch64-apple-darwin` and `x86_64-pc-windows-msvc` LLVM is linked into `rustc_driver`, which exports none of the C API. So the toolchain cannot serve a release, whose table has Apple silicon in tier 1.
- **Releases.** A user of yan has no Rust toolchain. A release ships the library beside `yan`, built from LLVM's pinned source for the targets yan has (x86-64, AArch64, WebAssembly), and the generator loads that file and no other. Rust's build, which has 19 targets, is 199 MB, 44 MB compressed with xz; the three-target build is measured when it is made. LLVM's licence is Apache 2.0 with the LLVM exceptions: its `LICENSE.TXT` goes into the release's notices, and the exceptions free the programs yan compiles from any notice. Pull request 19 below (#4741) makes that library.
- **Upgrades.** Rust promises neither the version nor the symbols. When the toolchain moves, `tools.llvm_probe` stops if `rustc -vV` differs from `llvm.toml`, if the library is missing, if it lacks any function that `ffi/llvm.yn` declares, or if the library itself reports another version. The generator asks the library too, and refuses to make a module with any LLVM but 22.1. All four were seen to fail, the last two with Ubuntu's LLVM 18.1.3 and 20.1.2.
- **Patches.** Rust's fork takes only changes already in LLVM's own repository and fixes for its build, with one older exception for SGX (rustc development guide, "Updating LLVM"). Its patches were not read one by one. Yan relies on none: before a release, the third leg of D9 runs over every program with the library that ships.
- **The way back.** `tools/llvm_probe.py` takes any library that `YAN_LLVM` names, and nothing but `ffi/llvm.yn` calls LLVM. With only the version number changed in that file and in `llvm.toml`, the whole probe passes on Ubuntu's LLVM 20.1.2.

The package calls the C API alone, so it needs neither LLVM's headers nor a C compiler: the initializers that are inline in the headers stand for functions it calls by name. Its declarations were compared with those of the `llvm-sys` crate for LLVM 22.1.

### D3: the runtime takes part in link-time optimization

1. For release builds `yan-rt` is also built as bitcode (`-Clinker-plugin-lto`), and ThinLTO inlines what is small (recommended). One implementation serves every backend.
2. `yan-rt` as object code only. It works from the first day, and is what D3 starts with, but each `list[i]` that goes through the runtime stays a call.
3. The generator writes small runtime operations inline. That is a second implementation of each, against practice 12.

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row:

### D4: calling convention

1. `fastcc` for Yan functions and `musttail` for `become`. LLVM guarantees a `musttail` call when caller and callee have the same prototype.
2. `tailcc` with `musttail`. It also allows different prototypes, and makes the callee pop the arguments that lie on the stack.

`main`, callbacks from C and task entries keep C-convention wrappers, as in Cranelift code.

Option 1 was decided first, because R260 seemed to require one prototype. The generator (#4714) found that it does not reach the code: a parameter of function type is two words, its code and what it captured, and `become f(x)` hands the callee only the second. `conformance/yag/run/failure/closure_fail_become_closure.yag` has such a call from `(ptr, ptr, i64)` to `(ptr, i64)`, which LLVM's verifier refuses under `fastcc`. LLVM's x86-64 and AArch64 targets have `tailcc`, and it passes arguments in the same registers. WebAssembly has no `tailcc`; its target (#4725) decides for itself.

Results go through an area that the caller passes when there are more than four (R1328), or more than x86-64 has result registers for, which is three integers and two floats: LLVM would otherwise make an area of its own, and a tail call has no way to pass that on.

- Decision: option 2 (2026-12-31, under standing acceptance, #2437; option 1 stood for a day)
- Row:

### D5: facts for the optimizer come last, and from MIR

R383 lists what the generator must tell LLVM: `noalias`, `nonnull`, ranges, `memory(...)` and the rest. A wrong one is a miscompile that no type check finds.

1. Every program agrees with the interpreter without them first. Then each fact is added on its own, read from the MIR text and never inferred, with a switch that leaves the facts out (recommended). A program that differs with the switch and agrees without it names the fault.
   - As built (#4719): `YAN_LLVM_FACTS=none` leaves the facts out. `tools.difftest --llvm-only` runs a program that differs once more without them and says whether it then agrees.
   - The first facts are about list blocks. Only the runtime writes the address and the count that a block starts with, so no store of the program does (`alias.scope`, `noalias`). `rt.list_push` names the size of an element, as `rt.list_at` does since #3345. The runtime call for an index out of range does not return in a program that runs no arms.
2. All facts from the first version on. A difference then has two possible causes.

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row:

### D6: ThinLTO and profiles run in lld

1. The generator writes one bitcode file with a summary for each Yan module, and the pinned `lld` runs ThinLTO at link time, as a subprocess (R1048) (recommended). The split does not depend on the number of threads, so the output is the same on every machine. A small C shim writes the summary, which LLVM's C API does not.
   - As built (#4720): no shim. LLVM's `embed-bitcode<thinlto;emit-summary>` pass, run by name through the C API, puts the same bitcode into the module, and the generator writes it to a file. LLVM has that pass for ELF and COFF, so on macOS the runtime stays object code (D3, option 2) until #4741.
   - As built: one file for the program, not one for each module. The MIR text is the whole program after monomorphization, so nothing is lost at run time, and the runtime's 64 modules are built in parallel and kept in lld's cache. #4780 splits the program when its build time asks for it.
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

Decided on #3085: one module of the `core` and `alloc` tiers that imports nothing, judged by the test in spec 23. The part of `yan-rt` those tiers use is built without `std`. `musttail` needs the tail-call feature of WebAssembly, which this target turns on.

- Decision: yes (lead, 2026-12-31, #3085)
- Row: R1621, R1622

### D9: the third leg of the differential law

1. `tools.difftest` runs LLVM code beside the interpreter, the checked machine and Cranelift. It reports from the first generator on, and blocks once no program differs or is refused that Cranelift accepts (recommended).
2. It blocks from the first generator on. Then nothing lands until the whole generator is written.

The leg compares with the interpreter at `--level release`, since that is what `yan build --release` builds. It runs when `yan-cg-llvm`, the generator, lies beside `yan`, where `tools.llvm_gen` puts it. A `yan` with no generator beside it still makes release builds with Cranelift; that ends when releases ship the generator (pull request 19).

CI's Rust toolchain has the LLVM (D2). The step that runs the leg is a workflow change in a pull request of its own.

- Decision: option 1, as recommended (2026-12-31, under standing acceptance, #2437)
- Row:

## Pull requests

| | Work | Waits for |
| --- | --- | --- |
| 1 | S0 closes (#852): the subset file and its lint (#1507), a build of a 10,000-line program (#1739), the callgrind figure | |
| 2 | Layouts and niches in the MIR text (#2270) | #1523 |
| 3 | The MIR reader in Yan: what it reads, printed again, is the same text over the corpus | 1 |
| 4 | The LLVM package: the C functions the generator needs, version 22 | 1 |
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
| 17 | The runtime of those tiers without `std` | 16 |
| 18 | The `wasm32-freestanding` target and its test | 9, 15, 17 |
| 19 | The LLVM library that a release ships, per host (D2) | 9 |

The longest chain is 1, 3, 5, 6, 9, 11, 12: seven. Beside it, 2, 4, 7, 8, 13, 15 and 16 can run at the same time as something else, so three sessions can work at once and a fourth would mostly wait. Speed against Rust (R389) can be measured from 11 on.

Size: the sizing study estimates 6,000 to 10,000 lines of Yan for 3 to 12. Cranelift's backend, which does the same translation, is 5,800 lines of Rust.

## Spec changes

22.2 and 22.4 (the version rule, bitcode of the runtime, ThinLTO in lld), 18.1 (`--pgo`), 24 (the third leg). Rows and cases land with the pull request that implements each.
