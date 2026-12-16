# Working on Yan

## Order of work

1. Get it working, 2. get it right, 3. make it fast. Never skip a stage and never start the next while
the previous is red. A PR states which stage it claims.

- Working: runs on interpreter and native; both outputs attached.
- Right: conformance case proposed via `conform/*`, differential run clean (`uv run python -m tools.difftest`; divergences go in `tools/difftest_allow.toml` with an issue), spec rows and code agree.
- Fast: callgrind figure against the committed baseline, recorded in the PR.

Laws and gates: [docs/development-laws.md](docs/development-laws.md).

## Issues

Issues are the source of truth for every step and to-do (lead, 2026-11-06; entry #449). On conflict, issues win.

1. Start: link the issue, or create it first. Title starts with the row id; labels `owner:`, `kind:`, `ms:`.
2. Progress: comment when a PR opens (link it), when blocked (one line, reason), and when scope changes.
3. Close: the PR body says `Closes #N`; merge closes it. Work that ends without a PR closes `not_planned` with a reason.
4. New work: every new decision, to-do or follow-up becomes an issue in the turn it is found, with `Depends on #N` lines, added to its milestone tracker. Search open issues for the row id first.
5. Decisions: under standing acceptance (below) an agent decides, opens a `kind:decision` issue with the
   choice, its evidence and the date, and closes it. A reserved decision is `owner:antonio kind:decision`;
   record his answer and date in a comment, then close.
6. Queue order: labels (`priority:P0`-`P3`, `status:in-progress`, `blocked:*`) set it and the `yan` project
   board shows it. Milestone work first: take the Ready issue in the earliest open milestone; rules
   in [docs/queue.md](docs/queue.md).

## Standing acceptance

STANDING ACCEPTANCE (lead, 2026-11-30, #2437), his words: "I want everything to be decided in the most
long-term, correct, robust, most like data, evidence-based and research-based way possible. And I want it
to be accepted right now. And without waiting for me in the future. Accept everything."

Wherever these rules say the lead decides, accepts or gives a card on a design question (an RFC item, a
spec row, a study's recommendation, a frozen name), the lead's acceptance is given in advance. Choose the
option the evidence supports for the long term (data, measurements, cited research), record it with that
evidence, and proceed; the PR merges on green.

Reserved to the lead: money, accounts, releases, public posts, gate approvals and waivers (a card that
lets a gate fail, such as spec debt growing), and the lead-owned paths: `tests/`, existing conformance
cases, `tools/guard.py`, CODEOWNERS and `.github/`.

## Changing the spec

CASE WITH ROW (lead decision 2026-11-16, #1025; replaces the 2026-11-12 spec freeze, exit met at 59.1
percent of rows without a case, 524 of 887, main 5f7a7e3): every new spec row lands with its conformance
case in the same PR, so spec debt cannot grow. A row with no case is not merged.

The spec is `spec/` (one file per top-level section). It changes only for accepted rows (standing
acceptance, above), in a PR that merges on green.

1. Research goes in a study (a Claude Doc artifact), listed the same day in `docs/research/README.md`.
2. A proposal is `rfcs/NNNN-slug.md` from `rfcs/0000-template.md`. Label items D1, D2. Never put an R
   number or a diagnostic code in a draft, a study or project memory.
3. After the lead decides, in the same PR: `uv run python tools/rows.py next N` for row numbers,
   `tools/rows.py next-code E3` (family) for codes, add the rows to `spec/rows.toml`, edit only the
   sections they change, then `tools/rows.py render` and `tools/rows.py check`.
4. If another PR took your numbers first, CI fails or the merge conflicts: merge main and renumber.

Never hand-edit the block between the `rows:` markers in `spec/appendix-a.md`.

## Paths

The guard protects `conformance/` and the top-level `tests/` (which does not exist yet), nothing else.
Crate tests (`crates/*/tests/`, inline `#[cfg(test)]` modules) are ordinary code: agents change them with
the code they test, and the conformance cases stay the oracle (#3733). Agents edit `conformance/` only in
a paired PR: one that adds spec rows and, in the same PR, the new cases that cite them (`# rows:` header
or `expect.toml`), with `conformance/manifest.json` regenerated (`uv run python tools/conform.py
--manifest conformance/manifest.json --report-only`) and, for new codes, additions to
`conformance/catalogue.toml`. Editing or deleting an existing case, or adding one that cites no new row,
goes in a separate PR the lead owns. CI's path guard (`tools/guard.py`) enforces this for every PR whose
author is not the lead, whatever the branch name; CODEOWNERS still sends every `conformance/` change to
the lead.

Row collisions: run `uv run python tools/rows.py renumber --base origin/main` before merging main into
the branch. It moves the branch's rows above main's top and rewrites spec, rows.toml and the branch's
own new cases, and regenerates the manifest.

## Practices

1. Backend PRs: run the new program on interpreter and native, attach both outputs. A native feature is not done without a matching interpreter result.
2. Bug fixes: file the reproducing case as a proposed `conform/*` change in the same sitting.
3. Every new E/W code lands with its crate symbol, catalogue entry and one case in the same PR set.
4. Before patching an ownership or span bug, grep the other passes for the same pattern. One issue, one analysis.
5. No new code in `yan-elab/src/lower.rs`, `yan-hir/src/raise.rs` or `yan-mir/src/lower.rs` without a split plan; put new lowering in a new module.
6. Perf claims use callgrind instruction counts, not wall time; record the figure in the PR.
7. Classify a red CI before retrying: infra signature (HTTP 5xx on elan/toolchain fetch) gets one rerun, a code failure never does. Max 2 CI-fix attempts per PR.
8. Number rows and codes last, as the final commit after merging main.
9. A PR that leaves a known hole files it as a numbered item in a gap issue (as #690, #709).
10. Mac threads get the lead's standing merge approval message attached by id.
11. When the queue ends, refresh the progress report (#351) and bench baseline (#350).
12. One fact, one representation: ownership, moves, spans and newtype identity are computed once and
    shared. A fix that adds a second representation is rejected.
13. Fail loud: an unsupported construct gets a diagnostic or a real implementation, never a silent
    fallback or a bare generic error.
14. Every figure in a report or README carries a commit and a date; progress and coverage figures are
    generated, not typed. Stale means older than 7 days.
15. A frozen name changes only by RFC and a lead card. Retired names do not appear outside the archive.
16. Spec debt (rows with no implementation or case) is reported in each progress report and must not grow
    across two consecutive reports without a lead card.
17. Run tests, builds, lints and CI-log reads through the `log-reader` subagent (Haiku) and read its
    summary; read raw output only when the summary is not enough. In cloud sessions sqz shortens the
    output of successful test and build commands (`.claude/hooks/`); failing output is never changed.
