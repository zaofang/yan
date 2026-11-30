# 0145: `--color`, `FORCE_COLOR` and the ASCII fallback

- Status: accepted
- Research: #2234, from the completeness gap audit (`docs/research/2026-11-30-completeness-gap-audit.md`)
- Rows: R1276

## Summary

R296 turns colour off under `NO_COLOR` or off a terminal and mentions an ASCII fallback without saying what triggers it. There is no way to force colour into a CI log, and no rule that colour is never the only signal. This RFC adds the flag, the precedence and the trigger.

## Decisions

### D1: colour choice, precedence and ASCII trigger

Recommended:

- `--color=auto|always|never` on every command, default `auto`.
- Under `auto`: `NO_COLOR` set and non-empty turns colour off; otherwise `FORCE_COLOR` set and non-empty turns it on; otherwise colour follows whether standard output is a terminal and `TERM` is not `dumb`. The flag beats both variables.
- Colour is never the only signal: the glyph, the severity word and a fix's `+` and `-` markers always print (WCAG 2.2 success criterion 1.4.1).
- The ASCII fallback applies when `TERM` is `dumb`, or when the first of `LC_ALL`, `LC_CTYPE` and `LANG` that is set names no UTF-8 codeset (`C`, `POSIX`, `en_US.ISO-8859-1`). It spells the glyphs `✗ ▲ ◆ ✓` as `x ! * ok` and drops the header's mark. With none of the three set, output stays Unicode: CI runners and containers commonly set no locale yet display UTF-8, and the severity words carry the meaning either way.
- The line format (18.2) is the screen-reader format: one diagnostic per line, no glyphs, no colour.

Prior art: cargo `--color=auto|always|never` and `CARGO_TERM_COLOR`; the `NO_COLOR` convention (no-color.org), which ranks above `FORCE_COLOR` as Python 3.13's `PYTHON_COLORS` handling and Node do; `FORCE_COLOR` from the Node and chalk ecosystem, honoured by Python 3.13, pytest and GitHub Actions guidance; ncurses' `TERM=dumb`. Alternative: treat an unset locale as `C` (ASCII), as POSIX defines it; rejected because it would strip glyphs from most CI logs that display them fine, for no gain in meaning.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1276

## Spec changes

- 18.2, prose rendering: colour, glyphs and the fallback (R1276).

## Implementation

`crates/yan-cli/src/term.rs`: `ColorChoice`, `colour`, `ascii`; `main.rs` passes `--color` once. Cases `cli/color-always` and `cli/color-never`; the environment triggers are unit-tested in `term.rs`, since cli cases do not set the environment. `tools/conform.py` reads `{version}` in a cli case's `expect.stdout` as the executor's own version, so the prose header does not pin a toolchain number.
