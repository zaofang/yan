# 0151: Toolchain-aware `yan add` and `yan update`

- Status: accepted
- Research: #2218, from the completeness gap audit (`docs/research/2026-11-30-completeness-gap-audit.md`)
- Rows: R1295

## Summary

`yan add` and `yan update` take the newest version outside the cool-off window without looking at its `yan` requirement, so a dependency can be moved past the root's toolchain and the next build stops with E025 (R1141). This RFC has `.info` carry each version's `yan` requirement and has `add` and `update` prefer versions the root's toolchain admits, saying which newer version they passed over. Pinning an exact toolchain per project is decided here too and lands after the release index.

## Decisions

### D1: prefer versions the root's toolchain admits

Recommended: a version's `.info` carries its manifest's `yan` requirement as `yan` (absent when the manifest names none). The bound is the root's `yan` requirement, or the installed toolchain when the root names none. A version whose requirement's lowest admitted version is above the bound's is passed over by `yan add` and `yan update` while another candidate satisfies the request. `yan add` writes the newest candidate within the bound and reports the newest one it passed over, `added @r/lib 1.2.0 (available: 1.4.0, requires yan 0.3.x)`; when no candidate is within the bound it falls back to the newest candidate and says so, `added @r/lib 1.4.0 (requires yan 0.3.x, above 0.2.x)`, and the build then reports E025. `yan update` moves only within the bound and reports the newest version it held back, `held back: @r/lib 1.4.0: requires yan 0.3.x, above 0.2.x`, as it already does for a ceiling (R1033). Minimal version selection at `yan lock` and builds is unchanged: it never picks a version newer than a requirement's minimum, so the toolchain bound matters only where a minimum is written.

Prior art: Cargo's MSRV-aware resolver (RFC 3537, default from Cargo 1.84): `incompatible-rust-versions = "fallback"` prefers versions whose `rust-version` the workspace's supports, falls back to the newest when none does, and prints the newer version it passed over (`available: v1.4.0, requires Rust 1.80`). Its bound is the workspace's `rust-version`, else the running toolchain, as here. The fallback keeps a request that only a newer toolchain can meet from failing at resolution, where the user cannot see why; E025 then names the requirement at build. Alternative: refuse versions above the bound outright (Cargo's `deny`); rejected, because a root that has not stated a requirement would be unable to add a package whose only versions need a newer toolchain, with no route but editing the manifest first.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1295

### D2: pin a project's toolchain

Recommended: `toolchain = "0.N.P"` in a root `package.yag` pins an exact toolchain, which `yan` fetches from the release index, verifies (19.6) and runs in place of itself, as Go 1.21's `toolchain` directive does. It needs the release index and `yan self update` (#1913) and the pre-1.0 numbering of #2217, so its spec text and row land with the implementation.

Prior art: Go 1.21 `toolchain` lines with automatic download; rustup's `rust-toolchain.toml`; Swift tools-version.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)

## Spec changes

- 19.3: `.info` carries `yan`.
- 19.4: toolchain bound for `add` and `update` (R1295).
- 20.3: points to 19.4.

## Implementation

`yan-cli`: `registry::Info.yan`, `deps::toolchain_bound` and `deps::too_new`; `add` orders candidates within the bound first and `update` holds back those above it. D2 is #2218's remaining part, after #2217 and #1913.
