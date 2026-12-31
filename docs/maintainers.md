# Maintainer notes

Internal detail moved out of the README on 2026-12-11: who owns which paths, how releases are cut, the
development commands, and the repository settings CI depends on. Newcomers start at the
[README](../README.md) and the [contributor guide](guides/contributing.md).

## Surfaces

| Surface | Ext | Status |
|---|---|---|
| Yan Agent | `.yag` | Built. Python-shaped, typed, written by LLMs; measured in total tokens per solved task. A lenient reader repairs common model mistakes, and R807 turns each missing Python builtin or method into a real std function or an N-code alias, never a bare E200. |
| Yan | `.yn` | Built. The human syntax, called plain Yan where it needs telling apart. |
| Yan Meta | `.ymt` | Research and canary surface, built after M1. |
| Yan Shell, Yan Binary Format, and the other named job surfaces | `.ynsh`, `.ybf`, ... | Named niche surfaces, none built. See [surfaces.md](surfaces.md). |

The compiler is written in Rust (R215), as one Cargo workspace (spec 22.2).

Status: generated per commit on the status page (`tools/status.py`, artifact `status`) and in the
`conformance-coverage` CI artifact. Design laws, pipeline and measured state: [architecture.md](architecture.md).
Accepted decisions and studies: [decisions-2026-11-04.md](decisions-2026-11-04.md), [studies/](studies),
[research/README.md](research/README.md).

The developer owns the spec, tests and gates; agents write the code, never edit top-level `tests/`, and add `conformance/` cases only in a paired PR (CLAUDE.md, Paths). Crate tests are ordinary code.
Authoritative documents: the Yan 0.1.0 spec (draft) in [`spec/`](../spec/README.md) and the 0.1.0 Development Roadmap.

## Layout

| Path | Owner | Notes |
|---|---|---|
| `spec/` | Antonio | Agents open spec PRs for accepted rows; Antonio merges them. Rows are registered in `spec/rows.toml`. |
| `conformance/`, `tests/` | Antonio | Agents propose changes in a separate PR and never edit these. CI rejects agent PRs that touch them, except new cases paired with new spec rows (CLAUDE.md, Paths). |
| `crates/` | agents | Cargo workspace, `yan-*` crates per spec 22.2 (`yan-yag`, `yan-yn`, `yan-core`, `yan-cli`, ...). Agent self-tests live in `#[cfg(test)] mod selftest` (SQ28). |
| `bench/` | agents | Benchmark set (R389): each program in Yan, typed Python and Rust, run by `bench/run.py`. |
| `tools/conform.py` | agents | Conformance runner (spec 24.1), independent of the implementation. Python, run with uv. |
| `tools/guard.py` | Antonio (CODEOWNERS) | Path guard used by CI. |
| `tools/rows.py` | agents | Change-row registry check (`spec/rows.toml`): duplicate rows, unregistered citations, stale Appendix A.1. `next` prints free row numbers. |
| `SPEC_QUESTIONS.md` | Antonio | Spec ambiguities; code cites them with `SPEC-Q`. |

Held-out evaluation tests live in a separate private repository that agents cannot read.

## Install from a release

Releases cover macOS (arm64, x86_64) and Linux (x86_64, arm64). The installer checks `SHA256SUMS`, and its
Sigstore signature when `cosign` is on `PATH`. `yan build` links with the system `cc`.

```sh
curl -fsSL https://github.com/zaofang/yan/releases/latest/download/install.sh | sh
brew install zaofang/yan/yan
```

## Releasing

Push a `v*` tag. [`release.yml`](../.github/workflows/release.yml) builds the four archives (`yan`,
`libyan_rt.a`, `LICENSE`, `NOTICE`, `THIRD_PARTY.md`, packed by `tools/release.py package`), checks `yan build --verify` on each, and
publishes `install.sh`, `yan.rb`, `yan.spdx.json`, the `yan grammar` files (`yan-agent.gbnf`,
`.xgrammar`, `.llguidance`), `SHA256SUMS` with its keyless Sigstore bundle, and build provenance and SBOM
attestations. Clean runners then time install to first `yan run` through the installer and the formula
(limit 60 s). The tap repository `zaofang/homebrew-yan` is updated when the `HOMEBREW_TAP_TOKEN` secret is
set.

## Development

```sh
cargo fmt --all --check && cargo clippy --all-targets -- -D warnings && cargo test
cargo build -p yan-cli
uv sync && uv run pytest -q tools/selftest
uv run python tools/conform.py --executor interp=target/debug/yan
```

An executor is any command that implements `CMD check --format json FILE` (prints a JSON array of
spec 18.2 diagnostic records) and `CMD run FILE`. Exit status 2 from either is a tool failure.

## Required repository settings

CI runs on GitHub-hosted runners only. Under Settings → Actions → General, require approval for all outside
contributors' workflow runs.

Branch protection on `main`: require a pull request, require review from Code Owners, and require
the `guard`, `canary`, `check`, `rust` and `formal` status checks.
Enable private vulnerability reporting under Settings → Code security.
