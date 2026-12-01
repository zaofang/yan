# 0140: Every `unsafe` block says why it is sound

- Status: accepted
- Research: #2213, from the completeness gap audit (`docs/research/2026-11-30-completeness-gap-audit.md`)
- Rows: R1268; code W865

## Summary

6.7 closes the list of undefined behaviour and 6.8 states what unsafe code may and may not assume, but nothing asks an `unsafe` block to say which of those obligations it meets. `yan audit` can list unsafe sites (R1017), and a reviewer then has to reconstruct the argument for each one. This RFC requires the argument in the source, next to the block, as a `-- safety:` comment, and makes its absence a lint.

## Decisions

### D1: a `-- safety:` comment on every `unsafe` block and `unsafe impl`

Recommended: an `unsafe` block or an `unsafe impl` in Yan carries a comment that starts `-- safety:`, either in the run of comment and attribute lines directly above it or at the end of the line that holds `unsafe`. The comment names the 6.8 obligations the block meets and why they hold. Without one the block is W865, at the `unsafe` keyword. An `unsafe fn` and an `unsafe trait` state obligations rather than meet them (as `pre` lines and as the trait's documentation), and an `unsafe extern` block is listed by `yan audit` as an FFI declaration, so none of them needs the comment. The check is lexical: the toolchain does not judge the argument, it only requires that one was written.

Prior art: Rust's `// SAFETY:` convention and clippy's `undocumented_unsafe_blocks` (warn by default in the Rust standard library's own lint set since 2022, which accepts the comment directly above or on the same line); Zig documents each kind of illegal behaviour but has no per-site rule. Alternative: a structured attribute such as `@safety("...")`; rejected, because the argument is prose for a reviewer, an attribute would add a second form of the same comment, and Rust's experience shows the comment form is enough to change practice.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1268; code W865

### D2: std denies W865, and `yan audit` prints the comment

Recommended: std's own lint set denies W865 (18.2, R819), so std never ships an unjustified block. `yan audit` lists each `unsafe` block (R1017) with the text of its `-- safety:` comment, so the audit shows the claim and the argument together.

Neither is implemented here. std has no `unsafe` block in Yan source and no package lint set yet, and `yan audit` does not yet list blocks (it lists `unsafe fn` and `unsafe impl`). Both are items of #2342, and their spec text and rows land with their implementation.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)

### D3: an unsafe guide

Recommended: `docs/guides/unsafe.md` teaches 6.6 to 6.8 with worked examples, each block written with its `-- safety:` comment, following the docs standards. It is documentation and adds no rows; it is item 3 of #2342.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)

## Spec changes

- 6.8: the `-- safety:` paragraph (R1268).
- 25: W865.

## Implementation

`crates/yan-yn/src/lexer.rs` reports W865 after layout. The existing conformance cases that have an `unsafe` block get a trailing `-- safety:` comment in a lead-owned change (#2341), which this PR depends on; the trailing form keeps their expected line and column numbers.
