"""Mirror the queue labels onto the repository's GitHub Project board.

Labels are the source of truth because every agent session can edit them; the board is a
view of them. Rules: docs/queue.md.

  board_sync.py setup --owner LOGIN --title TITLE --repo OWNER/NAME   (once, by the board's owner)
  board_sync.py sync --owner LOGIN --title TITLE --repo OWNER/NAME [--issue N]

Needs GH_TOKEN with project write access (classic: `project` and `repo` scopes).
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
import urllib.error
import urllib.request
from dataclasses import dataclass
from typing import Any

API = "https://api.github.com"

STATUS = ["Ready", "In progress", "Blocked", "Done"]
PRIORITY = ["P0", "P1", "P2", "P3"]
DEFAULT_PRIORITY = "P2"
BLOCKED = {
    "blocked:needs-mac": "needs Mac",
    "blocked:freeze": "freeze",
    "blocked:github": ".github",
    "blocked:full-pack": "full pack",
    "blocked:antonio": "waiting on Antonio",
    "blocked:other": "other",
}
IN_PROGRESS_LABEL = "status:in-progress"
ATTEMPTS = 8
WRITE_PAUSE = 1.0  # seconds; GitHub asks for at most 80 content-creating requests a minute
FIELDS = {
    "Status": STATUS,
    "Priority": PRIORITY,
    "Blocked reason": list(BLOCKED.values()),
}
DATE_FIELDS = ("Start date", "Target date")
OUR_ASSOCIATIONS = {"OWNER", "MEMBER", "COLLABORATOR"}
OUR_BOTS = {"dependabot[bot]", "coderabbitai[bot]"}


@dataclass(frozen=True)
class Item:
    number: int
    node_id: str
    is_pr: bool
    open: bool
    labels: frozenset[str]
    author: str
    association: str
    milestone: int | None = None


Schedule = dict[int, tuple[str, str]]


def schedule(milestones: list[dict[str, Any]]) -> Schedule:
    """Milestone number -> (start, target) for open milestones with a due date.

    Milestones run in number order, so each starts when the previous dated one is due.
    """
    out: Schedule = {}
    prev: str | None = None
    for m in sorted(milestones, key=lambda m: int(m["number"])):
        if not m.get("due_on"):
            continue
        target = str(m["due_on"])[:10]
        out[int(m["number"])] = (prev or str(m["created_at"])[:10], target)
        prev = target
    return out


def is_ours(item: Item) -> bool:
    return not item.is_pr or item.association in OUR_ASSOCIATIONS or item.author in OUR_BOTS


def desired(item: Item, dates: Schedule) -> dict[str, str | None]:
    """Field values the board should show for one issue or PR."""
    if not item.open:
        return {"Status": "Done", "Blocked reason": None}
    # An unknown blocked:* label still blocks; the issue's last comment says why.
    reasons = sorted(
        BLOCKED.get(label, BLOCKED["blocked:other"])
        for label in item.labels
        if label.startswith("blocked:")
    )
    if reasons:
        status = "Blocked"
    elif item.is_pr or IN_PROGRESS_LABEL in item.labels:
        status = "In progress"
    else:
        status = "Ready"
    priorities = sorted(
        {label.removeprefix("priority:") for label in item.labels if label.startswith("priority:")}
        & set(PRIORITY)
    )
    start, target = dates.get(item.milestone or 0, (None, None))
    return {
        "Status": status,
        "Priority": priorities[0] if priorities else DEFAULT_PRIORITY,
        "Blocked reason": reasons[0] if reasons else None,
        "Start date": start,
        "Target date": target,
    }


def item_from_rest(issue: dict[str, Any]) -> Item:
    return Item(
        number=issue["number"],
        node_id=issue["node_id"],
        is_pr="pull_request" in issue,
        open=issue["state"] == "open",
        labels=frozenset(label["name"] for label in issue["labels"]),
        author=issue["user"]["login"],
        association=issue.get("author_association", "NONE"),
        milestone=issue["milestone"]["number"] if issue.get("milestone") else None,
    )


def transient(errors: list[dict[str, Any]]) -> bool:
    """GitHub's generic server failure, a timeout or a rate limit, not a bad query."""
    for e in errors:
        text = f"{e.get('type', '')} {e.get('message', '')}".lower()
        if not any(
            k in text
            for k in ("something went wrong", "timeout", "timedout", "rate limit", "rate_limited")
        ):
            return False
    return True


def wait(attempt: int, why: str, retry_after: str | None = None) -> None:
    delay = int(retry_after) if retry_after and retry_after.isdigit() else min(300, 5 * 2**attempt)
    print(f"retry {attempt + 1} in {delay}s: {why[:200]}", file=sys.stderr, flush=True)
    time.sleep(delay)


class GitHub:
    def __init__(self, token: str) -> None:
        self.token = token

    def request(self, method: str, path: str, body: dict[str, Any] | None = None) -> Any:
        data = json.dumps(body).encode() if body is not None else None
        for attempt in range(ATTEMPTS):
            req = urllib.request.Request(
                API + path,
                data=data,
                method=method,
                headers={
                    "Authorization": f"Bearer {self.token}",
                    "Accept": "application/vnd.github+json",
                    "X-GitHub-Api-Version": "2022-11-28",
                },
            )
            try:
                with urllib.request.urlopen(req, timeout=60) as resp:
                    return json.load(resp)
            except urllib.error.HTTPError as err:
                # Secondary rate limits answer 403 or 429 with Retry-After.
                if err.code in (403, 429, 500, 502, 503, 504) and attempt < ATTEMPTS - 1:
                    wait(attempt, f"HTTP {err.code}", err.headers.get("Retry-After"))
                    continue
                raise SystemExit(
                    f"{method} {path}: HTTP {err.code}: {err.read().decode()}"
                ) from err
            except (urllib.error.URLError, TimeoutError) as err:
                if attempt < ATTEMPTS - 1:
                    wait(attempt, str(err))
                    continue
                raise SystemExit(f"{method} {path}: {err}") from err
        raise AssertionError("unreachable")

    def graphql(self, query: str, **variables: Any) -> Any:
        # Every query and mutation here is idempotent, so a transient failure is retried.
        for attempt in range(ATTEMPTS):
            out = self.request("POST", "/graphql", {"query": query, "variables": variables})
            errors = out.get("errors")
            if not errors:
                return out["data"]
            if transient(errors) and attempt < ATTEMPTS - 1:
                wait(attempt, errors[0].get("message", "GraphQL error"))
                continue
            raise SystemExit(f"GraphQL error: {json.dumps(errors)}")
        raise AssertionError("unreachable")

    def open_items(self, repo: str) -> list[Item]:
        items: list[Item] = []
        page = 1
        while True:
            batch = self.request("GET", f"/repos/{repo}/issues?state=open&per_page=100&page={page}")
            items += [item_from_rest(i) for i in batch]
            if len(batch) < 100:
                return items
            page += 1

    def milestones(self, repo: str) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        page = 1
        while True:
            batch = self.request(
                "GET", f"/repos/{repo}/milestones?state=open&per_page=100&page={page}"
            )
            out += batch
            if len(batch) < 100:
                return out
            page += 1

    def one_item(self, repo: str, number: int) -> Item:
        return item_from_rest(self.request("GET", f"/repos/{repo}/issues/{number}"))


PROJECT_Q = """
query($owner: String!, $number: Int!) {
  repositoryOwner(login: $owner) { ... on ProjectV2Owner { projectV2(number: $number) {
    id url
    fields(first: 50) { nodes {
      ... on ProjectV2FieldCommon { id name dataType }
      ... on ProjectV2SingleSelectField { options { id name color description } }
    } }
  } } }
}"""

# Only the fields sync writes, by name: reading every field value of 100 items per page made
# GitHub time out ("Something went wrong while executing your query").
VALUE_ALIASES = {"Status": "f0", "Priority": "f1", "Blocked reason": "f2"}
DATE_ALIASES = {"Start date": "d0", "Target date": "d1"}
ITEMS_Q = (
    """
query($id: ID!, $after: String) {
  node(id: $id) { ... on ProjectV2 { items(first: 50, after: $after) {
    pageInfo { hasNextPage endCursor }
    nodes {
      id
      content {
        ... on Issue { number state repository { nameWithOwner } }
        ... on PullRequest { number state repository { nameWithOwner } }
      }
"""
    + "".join(
        f'      {a}: fieldValueByName(name: "{n}") '
        "{ ... on ProjectV2ItemFieldSingleSelectValue { name } }\n"
        for n, a in VALUE_ALIASES.items()
    )
    + "".join(
        f'      {a}: fieldValueByName(name: "{n}") '
        "{ ... on ProjectV2ItemFieldDateValue { date } }\n"
        for n, a in DATE_ALIASES.items()
    )
    + """    }
  } } }
}"""
)

ADD_M = """
mutation($project: ID!, $content: ID!) {
  addProjectV2ItemById(input: {projectId: $project, contentId: $content}) { item { id } }
}"""

SET_M = """
mutation($project: ID!, $item: ID!, $field: ID!, $option: String!) {
  updateProjectV2ItemFieldValue(input: {projectId: $project, itemId: $item, fieldId: $field,
    value: {singleSelectOptionId: $option}}) { projectV2Item { id } }
}"""

SET_DATE_M = """
mutation($project: ID!, $item: ID!, $field: ID!, $date: Date!) {
  updateProjectV2ItemFieldValue(input: {projectId: $project, itemId: $item, fieldId: $field,
    value: {date: $date}}) { projectV2Item { id } }
}"""

CLEAR_M = """
mutation($project: ID!, $item: ID!, $field: ID!) {
  clearProjectV2ItemFieldValue(input: {projectId: $project, itemId: $item, fieldId: $field}) {
    projectV2Item { id }
  }
}"""


def project_number(gh: GitHub, owner: str, title: str) -> int | None:
    after: str | None = None
    while True:
        owner_node = gh.graphql(
            """query($owner: String!, $after: String) { repositoryOwner(login: $owner) {
                 ... on ProjectV2Owner { projectsV2(first: 100, after: $after) {
                   pageInfo { hasNextPage endCursor } nodes { number title } } } } }""",
            owner=owner,
            after=after,
        )["repositoryOwner"]
        if owner_node is None:
            raise SystemExit(f"no user or organization {owner!r}")
        page = owner_node["projectsV2"]
        found = [p["number"] for p in page["nodes"] if p["title"] == title]
        if found:
            return int(found[0])
        if not page["pageInfo"]["hasNextPage"]:
            return None
        after = page["pageInfo"]["endCursor"]


class Board:
    def __init__(self, gh: GitHub, owner: str, title: str) -> None:
        self.gh = gh
        number = project_number(gh, owner, title)
        if number is None:
            raise SystemExit(f"no project {title!r} in {owner}; run setup")
        project = gh.graphql(PROJECT_Q, owner=owner, number=number)["repositoryOwner"]["projectV2"]
        self.id: str = project["id"]
        self.url: str = project["url"]
        self.fields: dict[str, tuple[str, dict[str, str]]] = {}
        for field in project["fields"]["nodes"]:
            if field and field["name"] in DATE_FIELDS and field.get("dataType") == "DATE":
                self.fields[field["name"]] = (field["id"], {})
            if field and field["name"] in FIELDS and "options" in field:
                self.fields[field["name"]] = (
                    field["id"],
                    {o["name"]: o["id"] for o in field["options"]},
                )
        for name, options in FIELDS.items():
            have = self.fields.get(name, ("", {}))[1]
            missing = [o for o in options if o not in have]
            if missing:
                raise SystemExit(f"field {name!r} lacks options {missing}; run setup")
        for name in DATE_FIELDS:
            if name not in self.fields:
                raise SystemExit(f"no date field {name!r}; run setup")

    def items(self, repo: str) -> dict[int, tuple[str, dict[str, str]]]:
        """Board items of one repository: number -> (item id, current field values).

        The values carry the issue or PR state under the key "state" (OPEN, CLOSED, MERGED).
        """
        out: dict[int, tuple[str, dict[str, str]]] = {}
        after: str | None = None
        seen = 0
        while True:
            page = self.gh.graphql(ITEMS_Q, id=self.id, after=after)["node"]["items"]
            seen += len(page["nodes"])
            for node in page["nodes"]:
                content = node["content"]
                if not content or content["repository"]["nameWithOwner"] != repo:
                    continue
                values: dict[str, str] = {"state": content["state"]}
                for aliases, key in ((VALUE_ALIASES, "name"), (DATE_ALIASES, "date")):
                    for name, alias in aliases.items():
                        value = (node.get(alias) or {}).get(key)
                        if value:
                            values[name] = value
                out[content["number"]] = (node["id"], values)
            print(f"read {seen} board items", flush=True)
            if not page["pageInfo"]["hasNextPage"]:
                return out
            after = page["pageInfo"]["endCursor"]

    def add(self, node_id: str) -> str:
        item: str = self.gh.graphql(ADD_M, project=self.id, content=node_id)[
            "addProjectV2ItemById"
        ]["item"]["id"]
        return item

    def apply(self, item_id: str, have: dict[str, str], want: dict[str, str | None]) -> list[str]:
        """Write the fields that differ; return them as name=value."""
        written: list[str] = []
        for name, value in want.items():
            if have.get(name) == value:
                continue
            field_id, options = self.fields[name]
            if value is None:
                self.gh.graphql(CLEAR_M, project=self.id, item=item_id, field=field_id)
            elif name in DATE_FIELDS:
                self.gh.graphql(
                    SET_DATE_M, project=self.id, item=item_id, field=field_id, date=value
                )
            else:
                self.gh.graphql(
                    SET_M, project=self.id, item=item_id, field=field_id, option=options[value]
                )
            written.append(f"{name}={value or ''}")
            time.sleep(WRITE_PAUSE)
        return written


def sync(gh: GitHub, owner: str, title: str, repo: str, issue: int | None) -> int:
    board = Board(gh, owner, title)
    on_board = board.items(repo)
    dates = schedule(gh.milestones(repo))
    if issue is not None:
        item = gh.one_item(repo, issue)
        if not is_ours(item) or (not item.open and issue not in on_board):
            return 0
        item_id, have = on_board.get(issue) or (board.add(item.node_id), {})
        log(issue, board.apply(item_id, have, desired(item, dates)))
        return 0
    open_items = {i.number: i for i in gh.open_items(repo) if is_ours(i)}
    print(f"{len(open_items)} open issues and PRs to sync", flush=True)
    added = writes = 0
    finished = False
    try:
        for n, item in sorted(open_items.items()):
            if n not in on_board:
                on_board[n] = (board.add(item.node_id), {})
                added += 1
            item_id, have = on_board[n]
            writes += log(n, board.apply(item_id, have, desired(item, dates)))
        # Every closed item, Done or not, so a half-finished earlier write is retried; apply()
        # skips fields that already match. Open items absent from open_items are outside PRs
        # someone added by hand: not ours to manage.
        for n, (item_id, have) in sorted(on_board.items()):
            if n not in open_items and have.get("state") != "OPEN":
                done = {"Status": "Done", "Blocked reason": None}
                writes += log(n, board.apply(item_id, have, done))
        finished = True
    finally:
        # Also on failure, so a partial run shows what landed; a rerun resumes from the board.
        end = "" if finished else " (stopped early; rerun to finish)"
        print(f"{board.url}: {len(open_items)} open, {added} added, {writes} field writes{end}")
    return 0


def log(number: int, written: list[str]) -> int:
    if written:
        print(f"#{number}: {', '.join(written)}", flush=True)
    return len(written)


def option_ids_supported(gh: GitHub) -> bool:
    """Whether updateProjectV2Field can keep existing options by id (and so their item values)."""
    t = gh.graphql(
        """{ __type(name: "ProjectV2SingleSelectFieldOptionInput") { inputFields { name } } }"""
    )["__type"]
    return any(f["name"] == "id" for f in (t or {}).get("inputFields") or [])


def setup(gh: GitHub, owner: str, title: str, repo: str) -> int:
    number = project_number(gh, owner, title)
    if number is None:
        # The boards already exist; never create a second one under a mistyped title.
        raise SystemExit(f"no project {title!r} in {owner}; pass the existing board's exact title")
    project = gh.graphql(PROJECT_Q, owner=owner, number=number)["repositoryOwner"]["projectV2"]
    name, repo_name = repo.split("/")
    repo_id = gh.graphql(
        "query($o: String!, $n: String!) { repository(owner: $o, name: $n) { id } }",
        o=name,
        n=repo_name,
    )["repository"]["id"]
    try:
        gh.graphql(
            """mutation($p: ID!, $r: ID!) {
                 linkProjectV2ToRepository(input: {projectId: $p, repositoryId: $r}) {
                   repository { id } } }""",
            p=project["id"],
            r=repo_id,
        )
    except SystemExit as err:
        # GitHub may refuse the link (a user's board, an org's repo); sync does not need it.
        print(f"board not linked to {repo}: {err}")
    existing = {f["name"]: f for f in project["fields"]["nodes"] if f}
    for field in DATE_FIELDS:
        if field in existing and existing[field].get("dataType") != "DATE":
            raise SystemExit(f"field {field!r} exists but is not a date field; rename it first")
    for field in FIELDS:
        if field in existing and "options" not in existing[field]:
            raise SystemExit(f"field {field!r} exists but is not single select; rename it first")
    keeps_ids = option_ids_supported(gh)
    for field, options in FIELDS.items():
        opts = [{"name": o, "color": "GRAY", "description": ""} for o in options]
        if field in existing:
            have = existing[field]["options"]
            names = {o["name"] for o in have}
            if set(options) <= names:
                continue
            missing = [o for o in options if o not in names]
            if not keeps_ids:
                # Without option ids GitHub rebuilds every option and clears item values,
                # including board-only ones sync cannot restore. The UI keeps them.
                raise SystemExit(
                    f"field {field!r} lacks options {missing}; add them in the board's field "
                    "settings, then run setup again"
                )
            kept = [
                {
                    "id": o["id"],
                    "name": o["name"],
                    "color": o["color"],
                    "description": o["description"],
                }
                for o in have
            ]
            extra = sorted(names - set(options))
            if extra:
                print(f"{field}: kept options {extra}; sync never sets them")
            gh.graphql(
                """mutation($f: ID!, $o: [ProjectV2SingleSelectFieldOptionInput!]) {
                     updateProjectV2Field(input: {fieldId: $f, singleSelectOptions: $o}) {
                       projectV2Field { ... on ProjectV2SingleSelectField { id } } } }""",
                f=existing[field]["id"],
                o=kept + [o for o in opts if o["name"] not in names],
            )
        else:
            gh.graphql(
                """mutation($p: ID!, $n: String!, $o: [ProjectV2SingleSelectFieldOptionInput!]) {
                     createProjectV2Field(input: {projectId: $p, dataType: SINGLE_SELECT,
                       name: $n, singleSelectOptions: $o}) {
                       projectV2Field { ... on ProjectV2SingleSelectField { id } } } }""",
                p=project["id"],
                n=field,
                o=opts,
            )
    for field in DATE_FIELDS:
        if field not in existing:
            gh.graphql(
                """mutation($p: ID!, $n: String!) {
                     createProjectV2Field(input: {projectId: $p, dataType: DATE, name: $n}) {
                       projectV2Field { ... on ProjectV2Field { id } } } }""",
                p=project["id"],
                n=field,
            )
    print(f"project {number}: {project['url']}")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("setup")
    s.add_argument("--owner", required=True)
    s.add_argument("--title", required=True)
    s.add_argument("--repo", required=True)
    y = sub.add_parser("sync")
    y.add_argument("--owner", required=True)
    y.add_argument("--title", required=True)
    y.add_argument("--repo", required=True)
    y.add_argument("--issue", type=int)
    args = parser.parse_args(argv)
    token = os.environ.get("GH_TOKEN", "")
    if not token:
        raise SystemExit("GH_TOKEN is not set")
    gh = GitHub(token)
    if args.cmd == "setup":
        return setup(gh, args.owner, args.title, args.repo)
    return sync(gh, args.owner, args.title, args.repo, args.issue)


if __name__ == "__main__":
    sys.exit(main())
