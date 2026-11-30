# 0122: Locked system libraries

- Status: accepted
- Research: #2221, #1391, `docs/research/2026-11-16-capability-security-review.md` (F4),
  `docs/research/2026-11-30-completeness-gap-audit.md`
- Rows: filled in when the rows PR lands

## Summary

An extern block names a library by a bare link name (12.1). Today both backends turn `link "z"` into
`libz.so`, `libz.so.6`, `libz.so.1` or `libz.dylib` at the first call and let the platform loader
search for it, so the file that runs depends on the host and on `LD_LIBRARY_PATH` or `DYLD_*`, and
nothing records which one ran. 12.8 gives the manifest a `native` table with no schema for finding a
system library. #2221 decided that discovery runs at `yan lock`, never at build, that the lock
records what it found, and that release builds use only locked or bundled libraries. This RFC turns
that decision into rules: what discovery looks for, which record is shared and which is the host's,
how a program loads a library, what a release build accepts, and what `yan audit` shows.

## Evidence

- **A committed lock cannot hold host paths.** `yan.lock` is committed and shared (19.1). A system
  library's directory differs by distribution (`/lib/x86_64-linux-gnu/libz.so.1` on Debian,
  `/usr/lib64/libz.so.1` on Fedora) and its bytes differ by patch level. Cargo, npm, Go and uv record
  no system library state in their locks for this reason; Nix's `flake.lock` records store hashes only
  because Nix builds the libraries itself.
- **The portable fact is the soname.** An ELF executable records `DT_NEEDED` sonames (`libz.so.1`),
  not paths, and the soname changes exactly when the ABI does. Mach-O records install names
  (`/usr/lib/libz.1.dylib`) the same way. The unversioned `libz.so` is a development symlink that
  many hosts lack, which is why `open` tries several names today.
- **macOS system libraries have no file to digest.** Since macOS 11 the system libraries live only
  in the dyld shared cache; `dlopen("/usr/lib/libz.1.dylib")` succeeds with no file at that path.
- **The environment is not a privilege boundary, but it is a reproducibility hole.** The loader
  ignores `LD_LIBRARY_PATH` and `DYLD_*` for set-user-ID programs (glibc secure-execution mode,
  macOS SIP), and anyone who can set them can also preload code. The finding (#1391, severity Low) is
  that the library a run used is neither chosen nor recorded by the toolchain.
- **Loading runs code.** `dlopen` runs the library's constructors and those of its dependencies, so
  a review command that loads libraries to report their paths executes foreign code.
- **Prior art for discovery:** Cargo `links` with the pkg-config crate (a build script asks
  pkg-config), Zig `linkSystemLibrary` (pkg-config, then system paths), cgo `#cgo pkg-config`. All
  ask pkg-config first and fall back to the loader's default search; none records the result.

## Decisions

### D1: discovery at lock time, per target

`yan lock`, `add`, `update` and a locked build that finds the lock stale resolve every extern library
in the root's normal-dependency closure for each target the root builds, and never at `yan build` or
`yan run`. For a link name `x` discovery asks pkg-config for `x` (its `libdir` and the library file
there), then searches the loader's default path (`ld.so.cache` and the default directories on Linux,
the dyld default paths and shared cache on macOS). Only the toolchain's own search runs: neither
`LD_LIBRARY_PATH` nor `DYLD_*` is read. A library discovery cannot find fails `yan lock` with an error
naming the library, the link name and the places searched.

Options weighed: discovery at every build (the status quo, unrecorded and host-dependent), discovery
in a package build script (Cargo; runs package code at resolution, which 19.2 forbids). Recommended:
lock time, because that is when the lock already pins everything else and when a human is present.

- Decision: accepted as recommended, 2026-11-30, under Antonio's standing instruction of 2026-11-30
  (take the most long-term, correct, evidence-based option).

### D2: the lock records the soname; the host records the file

Each `libs` entry of `yan.lock` (R1034) gains, per target, `soname`: the exact name the loader is
given (`libz.so.1`, `/usr/lib/libz.1.dylib`). It is portable across hosts of one target, committed,
and compared like the rest of the lock. The file discovery found on this host is recorded in
`.yan/host.lock`, which is never committed: per target and library, its absolute `path` and the
SHA-256 `digest` of its bytes, or for a shared-cache image the marker `cache` and the OS build
version, since no file exists.

Options weighed: path and digest in `yan.lock` (the literal reading of #2221; every second machine
or distribution rewrites the committed lock, and a locked build on another host fails), soname only
(portable but records nothing about what ran). Recommended: both, split by who can share them.

- Decision: accepted as recommended, 2026-11-30, as D1.

### D3: a program loads each library once, at startup, by its recorded path

Interpreter and native code load every extern library the program declares before `main` starts,
from the path in `.yan/host.lock` for the running target (the path is embedded in a built executable),
once per process. A library that does not load ends the program before `main` with an error naming
the library and the path; no call reaches a half-loaded set. The bare-name fallback list goes away.
The library's own dependencies are still found by the loader by soname, which this RFC does not
change.

- Decision: accepted as recommended, 2026-11-30, as D1.

### D4: `yan build` and `yan run` check the digest

Before compiling, `yan build` and `yan run` compare each declared library's file with its
`.yan/host.lock` digest. A difference is a warning naming the library, the path and both digests,
with the fix `yan lock`; the build goes on with the file as it is. A missing host record runs
discovery for this host only (D1) and writes `.yan/host.lock`, never `yan.lock`.

Options weighed: an error (blocks every system update until a re-lock; system package managers update
libraries in place within a soname, which is ABI-compatible by design), no check (a changed library
goes unseen). Recommended: a warning in development builds; release builds are governed by D5.

- Decision: accepted as recommended, 2026-11-30, as D1.

### D5: release and registry builds use no discovered library

A release or registry build (19.5) refuses a system library found by discovery. An extern library
there must be bundled with the toolchain (R639), built from the package's C sources with the pinned
clang (12.8), or a member of the platform's system interface, which the toolchain lists per target
(Linux: `c`, `m`, `dl`, `pthread`, `rt`; macOS: `System`; Windows: `kernel32`, `user32`, `ws2_32`,
`bcrypt`, `ntdll`). A system-interface library is linked by soname and never digested, since the
platform guarantees its ABI. Any other library in a release build is an error naming the library and
the three ways to satisfy the rule.

- Decision: accepted as recommended, 2026-11-30, as D1.

### D6: `yan audit` reads the records and never loads a library

Each `foreign_lib` finding adds the soname per target from `yan.lock` and, when `.yan/host.lock` has
it, the path and digest on this host. `yan audit` never calls `dlopen`, so reviewing a package runs
none of its foreign code. A library with no record is shown as `not locked`.

- Decision: accepted as recommended, 2026-11-30, as D1.

## Spec changes

- 12.1: link names load by recorded path, once, at startup (D3).
- 12.8: the `native` table's discovery rules (D1), the system interface list (D5).
- 19.1: `libs` entries gain `soname` per target; `.yan/host.lock` and its fields (D2).
- 19.2: discovery runs at resolution, never at build (D1).
- 19.5: release builds refuse discovered libraries (D5); the digest warning (D4).
- 12.10: `yan audit` `foreign_lib` detail (D6).
- 25: one error for an undiscoverable library (D1), one for a discovered library in a release build
  (D5), one warning for a changed library (D4).

The rows, codes and cases land with the implementation in one paired PR, after this RFC merges.
