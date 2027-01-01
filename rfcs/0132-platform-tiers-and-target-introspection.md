# 0132: Platform tiers and target introspection

- Status: accepted (2027-01-01, under standing acceptance #2437)
- Research: [completeness gap audit](../docs/research/2026-11-30-completeness-gap-audit.md), items 3,
  #2202 and #2203; this file (Prior art)
- Rows: R1684 to R1687

## Summary

Law 7 promises bit-identical results on every "supported target" (2) and 24 speaks of "tier-1
platforms", but no section says which hosts are supported or what a tier promises; only embedded
targets have tiers (R326). Nor can code ask which target it is built for: stage 0 runs "with target
semantics" (10.4) but exposes no target value, so per-OS code (paths, extern blocks, the self-hosted
compiler) has no spelling. This RFC adds a host tier table with OS and libc floors (#2202), a stage-0
`std.meta.target()` read through the existing `comptime if`, per-target files for extern blocks, and
`yan check --all-targets`, so untaken branches are still checked (#2203).

## Prior art

- Rust target tier policy (RFC 2803) and platform support list: tier 1 "guaranteed to work" (full
  test suite in CI on every merge, release binaries), tier 2 "guaranteed to build" (release binaries,
  tests not always run), tier 3 no promise. Floors are part of each entry, and raising them is
  announced (Rust raised its Apple minimums in 2023). Rust demoted `x86_64-apple-darwin` to tier 2 in
  2025 (RFC 3841) when hosted Intel Mac runners ran out, which is the case of Yan's release matrix too.
- Go: one minimum-requirements entry per port (OS version and CPU level), ports dropped by proposal.
- Swift: a platform support table with OS floors per platform.
- Zig: `@import("builtin").target` (os, cpu arch and features, abi) is an ordinary comptime value read
  by `if` and `switch`; only the taken branch is analysed, so untaken branches can rot until a build for
  that target. There is no second conditional language.
- Rust `#[cfg(target_os = "...")]` and Go build tags and `_linux.go` file suffixes: a separate
  conditional language over strings, where a misspelled key is silently false.

## Decisions

### D1: Host tiers and what each promises

A spec table lists every host target with its tier, floor and guarantee. A target not in the table is
tier 3.

| Tier | Promise |
| --- | --- |
| 1 | The full conformance suite passes on the interpreter and native, law 7 bit-identity is checked by the golden runs, CI runs on every PR, and toolchain release binaries ship. |
| 2 | The toolchain builds in CI on every PR, a named conformance subset (24) passes, and release binaries ship. |
| 3 | No promise; code may build if the backend supports the triple. |

A "supported target" (law 7) is a tier 1 or tier 2 target. Promoting, demoting or dropping a target,
or raising a floor, is an RFC. Embedded tiers stay as R326.

Options weighed: two tiers (supported or not), or Rust's three. Three keep a target with binaries but
without full CI (Intel macOS, Windows until #367) honest about what is tested.

Recommendation: as written.

- Decision (2027-01-01): as written, with these changes. A tier is a promise of a toolchain release, not of each pull request:
  CI has x86-64 Linux alone today, and the table would be false on the day it lands. `wasm32` is tier 3 until
  #2208 gives it a system.
- Row: R1684

### D2: The initial table and floors

| Target | Tier | Floor |
| --- | --- | --- |
| `x86_64-unknown-linux-gnu` | 1 | glibc 2.28, x86-64-v3 (1, 11.1) |
| `aarch64-unknown-linux-gnu` | 1 | glibc 2.28, ARMv8 |
| `aarch64-apple-darwin` | 1 | macOS 14 |
| `x86_64-apple-darwin` | 2 | macOS 14, x86-64-v3 |
| `x86_64-pc-windows-msvc` | 2 | Windows 10, x86-64-v3; tier 1 when #367 lands its CI |
| `wasm32-wasip2` | 2 | WASI 0.2 (#2208) |

glibc 2.28 is the RHEL 8 and Debian 10 baseline, the oldest distributions still in vendor support.
macOS 14 is the oldest release Apple still patches (Sonoma 14.8 security updates through 2026).
`x86_64-apple-darwin` is tier 2 for the reason Rust demoted it: CI runners for Intel Macs are going.
Release binaries are built against the floor (glibc symbol versions, `MACOSX_DEPLOYMENT_TARGET=14.0`).
`release.yml` is lead-owned and follows the table in a separate change.

Recommendation: as written.

- Decision (2027-01-01): as written, with `aarch64-apple-darwin` from the M1 on, which the release code is made for already, and
  `wasm32` in the place of `wasm32-wasip2` until #2208. The C types of each were compared with what clang 18
  gives for the triple: `char` has no sign on AArch64 Linux, and `long` has 32 bits on Windows.
- Row: R1684

### D3: `std.meta.target()`

`target() -> Target` is a stage-0 function in `std.meta`. It returns the target the program is being
built for; the interpreter and `yan run` build for the host, so both executors agree.

```
type Target = {
    triple: str,              # the canonical triple of D2
    os: Os,
    arch: Arch,
    abi: Abi,
    platform: Platform,
    pointer_bits: int,
    endian: Endian,
    features: list[str],      # enabled CPU features, LLVM names, sorted ("fma", "avx2", "neon")
}
@non_exhaustive type Os = Linux() | Macos() | Windows() | Wasi() | Bare()   # Bare: no OS (embedded, freestanding wasm)
@non_exhaustive type Arch = Amd64() | Arm64() | Wasm32() | Thumb() | Riscv32()
@non_exhaustive type Abi = Gnu() | Musl() | Msvc() | Eabi() | Eabihf() | Native()
type Platform = Hosted() | Freestanding()          # 17.1
type Endian = Little() | Big()
```

`Os`, `Arch` and `Abi` are sums, not strings, so a misspelled OS is E200 rather than a branch that is
silently never taken (the weakness of `cfg` strings and build tags). They are `@non_exhaustive`, so a
`match` outside std needs a wildcard arm and adding a target is not a breaking change. Architecture
names follow Go (`Amd64`, `Arm64`) because 13.1 type names have no two consecutive capitals and no
underscore. `features` is the set the build enables (`--target-cpu` and the release floor), not what
the running machine has; run-time dispatch stays `@multiversion` (11.3).

Options weighed: Zig's comptime value, or `cfg` attributes and a second language. The value needs no
new syntax: `comptime if` already checks only its taken branch (10.4).

Recommendation: as written.

- Decision (2027-01-01): as written, without `platform`. Whether a program has the `std` tier is the choice of its manifest (17.1),
  on a hosted system too, so it is no fact of the machine; `os` is `Bare()` where there is no system. `features`
  is a function, `meta.target_has(feature)`: a list would make each call of `meta.target` ask for memory, which
  a program without an `alloc` handler does not have, and a name that is in no list would be false in silence,
  the weakness of `cfg` above, where the function's `requires` fails. Its names are what clang 18 lists for the processor
  of each release, without the settings that are no instructions (`outline-atomics`, `zcm`).
- Row: R1685

### D4: Reading the target

`comptime if` (`#if` in Yan) on a condition that reads `target()` checks only the taken branch, as
for any stage-0 condition. A plain `if` on it is folded with both branches checked, so Yan Agent, which
may call `target()` but defines no reflective code, gets portable code whose branches all type-check on
every target. An item's hash includes the target exactly when its stage-0 evaluation reads `target()`,
directly or through a stage-0 call, the way `embed` records the content hash (10.4), so caches and
`--verify` stay correct and other items stay shared across targets.

Recommendation: as written.

- Decision (2027-01-01): as written. `meta.target` is a function written in Yan whose body is the description of the target, so
  every backend and stage 0 run the same code, and the hash of an item that calls it covers the body.
- Row: R1685

### D5: Per-target files for extern blocks

Under a package's `ffi/` directory only, a module may be split by OS suffix: `libc.linux.yn`,
`libc.macos.yn`, `libc.windows.yn` (lowercase `Os` variant names). The build for a target takes the
file whose suffix is its OS, else the unsuffixed file; both a suffixed and an unsuffixed file for one
OS, or two files with one suffix, is an error. Outside `ffi/` a suffix is part of the module name, as
today. Every OS variant of one module MUST declare the same items with the same signatures, which
`yan check --all-targets` checks (D6), so callers stay target-independent.

Options weighed: suffixes everywhere (Go), or `comptime if` only. Extern blocks differ per OS in
linkage and symbol names, where a file per OS reads better; everywhere else `comptime if` keeps one
mechanism.

Recommendation: as written.

- Decision (2027-01-01): as written, with two changes. A file that names no system serves each system that has no file of its own,
  so it is no error beside one that does: four systems often share what one does otherwise. And the files are
  compared in each `yan check`, not only under `--all-targets`, since that costs a parse of the files of `ffi/`.
  They may differ where systems do: the linked library, a function's body, a constant's value, what a newtype
  holds and what is private.
- Row: R1686

### D6: `yan check --all-targets`

`yan check --all-targets` checks the package once per tier 1 and tier 2 target of D2, taking each
target's branches and `ffi/` files, and reports each diagnostic with the target it came from. CI for a
package that reads `target()` runs it. A target can be named instead: `yan check --target t`.

Options weighed: tier 1 only (#2203), or tiers 1 and 2. Windows is tier 2 until #367, and it is where
untaken branches rot first; a check costs no runner for that OS, so every supported target is checked.

Recommendation: tiers 1 and 2.

- Decision (2027-01-01): tiers 1 and 2, as recommended. Each target is checked in a process of its own, since a process compiles for
  one target.
- Row: R1687

## Spec changes

1 (Targets) points to the new table; 2 (law 7) defines a supported target as tier 1 or 2; 17 gains
the table and tier promises of D1 and D2 (beside R326), and `target()` and its types under std.meta
(R939's paragraph); 10.4 gains D4; 12 gains D5; 18 gains `--all-targets` and `--target` on
`yan check`; 24 names the tier 2 conformance subset.
