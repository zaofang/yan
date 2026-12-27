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

1. Milestone work first (Antonio, 2026-12-11). Take the Ready issue in the earliest open milestone
   (lowest milestone number), highest priority first within it, then the lowest issue number.
   P0s and issues that block main CI come first, whatever their milestone. Issues outside the
   current milestone, such as audits, fuzz findings, gaps and research radar, wait until it is
   empty; then take the next milestone's issues. Finish your own open PRs before claiming new
   work. Never invent an order.
2. Claim it: add `status:in-progress` before the first commit.
3. Stuck: add one `blocked:*` label, remove `status:in-progress`, comment one line with the
   reason, and take the next item. Remove the `blocked:*` label when the block clears.
4. File every new issue with a priority label (P2 unless the work says otherwise).
5. Priorities change only on Antonio's word, his own or relayed with his message. Record it in a
   comment on the issue with the date.
6. Don't start audit sweeps, gap hunts or research-radar filing to fill idle time. While
   working, file a bug issue only for a real bug of medium severity or higher. File every
   decision, to-do or follow-up found while working, as CLAUDE.md requires.

The queue files kept outside the repository until 2026-12-11 are history; this page replaces them.

## Next item

Prints the first five Ready issues in queue order: P0s, then by milestone, priority (no label
counts as P2) and number. Issues that block main CI have no label of their own, so check main's
CI first: if it is red, fixing it comes before anything listed.

```
gh api -X GET search/issues --paginate -f per_page=100 -f q="repo:zaofang/yan is:issue is:open \
-label:status:in-progress" \
  --jq '.items[] | select(all(.labels[].name; startswith("blocked:") | not))
    | ([.labels[].name | select(IN("priority:P0", "priority:P1", "priority:P2", "priority:P3"))
      | ltrimstr("priority:P") | tonumber] | min // 2) as $p
    | "\(if $p == 0 then 0 else 1 end)\t\(if .milestone.state == "open" then .milestone.number else 999 end)\t\($p)\t\(.number)\t\(.milestone.title) P\($p) #\(.number) \(.title)"' |
  sort -n -k1,1 -k2,2 -k3,3 -k4,4 | head -5 | cut -f5-
```
