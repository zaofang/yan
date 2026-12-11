# Queue order

Labels on issues hold the order of work. The `yan` project board in the zaofang org (the
repository's Projects tab) shows them; `tools/board_sync.py`, run by `.github/workflows/board.yml`
on every issue and PR event and nightly, keeps it in step. Edit labels, never the board: the next
sync overwrites board edits. Until that workflow and its token are installed from the Mac
(#3511), the board changes only when someone runs the sync by hand; the labels stay current.

## Labels

| Label | Meaning |
|---|---|
| `priority:P0` | Current focus, set by Antonio. |
| `priority:P1` | Next. |
| `priority:P2` | Normal. An issue with no priority label counts as P2. |
| `priority:P3` | Low, or parked until Antonio picks it up. |
| `status:in-progress` | Claimed by a queue session. |
| `blocked:needs-mac` | Needs the Mac or an admin merge from it. |
| `blocked:freeze` | Held by a freeze. |
| `blocked:github` | Touches `.github/`; needs an admin merge. |
| `blocked:full-pack` | Needs a full-pack or other heavy run. |
| `blocked:antonio` | Waiting on Antonio: a reserved decision, a lead-owned path or a parked item. |
| `blocked:other` | Anything else; the issue's last comment says what. |

Board Status follows from the labels: Done when closed, Blocked with any `blocked:*` label, In
progress with `status:in-progress` or for an open PR, Ready otherwise.

## Roadmap

Each open milestone has a due date, an estimate from the open issue count and the last two weeks'
close rate (the milestone's description says when it was made). The board sets each item's Start
date to the previous milestone's due date and its Target date to its own milestone's; the Roadmap
view draws them. Re-estimate when a date is more than a week off.

## Rules for queue sessions

1. Take the Ready issue with the highest priority. Ties go to the earliest open milestone (lowest
   milestone number), then to the lowest issue number. Never invent an order.
2. Claim it: add `status:in-progress` before the first commit.
3. Stuck: add one `blocked:*` label, remove `status:in-progress`, comment one line with the
   reason, and take the next item. Remove the `blocked:*` label when the block clears.
4. File every new issue with a priority label (P2 unless the work says otherwise).
5. Priorities change only on Antonio's word, his own or relayed with his message. Record it in a
   comment on the issue with the date.

The queue files kept outside the repository until 2026-12-11 are history; this page replaces them.

## Next item

```
for p in P0 P1 P2 P3; do
  f="label:priority:$p"
  # No priority label counts as P2, so the P2 pass takes those too.
  [ "$p" = P2 ] && f="-label:priority:P0 -label:priority:P1 -label:priority:P3"
  gh api -X GET search/issues --paginate -f per_page=100 -f q="repo:zaofang/yan is:issue is:open $f \
-label:status:in-progress -label:blocked:needs-mac -label:blocked:freeze -label:blocked:github \
-label:blocked:full-pack -label:blocked:antonio -label:blocked:other" \
    --jq '.items[] | "\(.milestone.number // 999)\t\(.number)\t\(.milestone.title)\t\(.title)"' |
    sort -n -k1,1 -k2,2 | head -5 | cut -f2-
done
```
