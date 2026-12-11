from typing import Any

from tools import board_sync as bs

DATES: bs.Schedule = {3: ("2026-12-11", "2027-01-03")}


def item(
    *labels: str, is_pr: bool = False, open: bool = True, association: str = "OWNER"
) -> bs.Item:
    return bs.Item(1, "I_1", is_pr, open, frozenset(labels), "amteb", association)


def test_plain_open_issue_is_ready_at_default_priority() -> None:
    assert bs.desired(item(), DATES) == {
        "Status": "Ready",
        "Priority": "P2",
        "Blocked reason": None,
        "Start date": None,
        "Target date": None,
    }


def test_priority_label_sets_priority_and_highest_wins() -> None:
    assert bs.desired(item("priority:P3", "priority:P0"), DATES)["Priority"] == "P0"


def test_blocked_label_wins_over_in_progress() -> None:
    want = bs.desired(item("status:in-progress", "blocked:needs-mac"), DATES)
    assert want["Status"] == "Blocked" and want["Blocked reason"] == "needs Mac"


def test_open_pr_and_claimed_issue_are_in_progress() -> None:
    assert bs.desired(item(is_pr=True), DATES)["Status"] == "In progress"
    assert bs.desired(item("status:in-progress"), DATES)["Status"] == "In progress"


def test_closed_is_done_and_clears_reason() -> None:
    want = bs.desired(item("blocked:freeze", open=False), DATES)
    assert want == {"Status": "Done", "Blocked reason": None}


def test_milestone_dates_reach_the_item() -> None:
    dated = bs.Item(1, "I_1", False, True, frozenset(), "amteb", "OWNER", milestone=3)
    want = bs.desired(dated, DATES)
    assert (want["Start date"], want["Target date"]) == DATES[3]


def test_schedule_chains_milestones_in_number_order() -> None:
    ms: list[dict[str, Any]] = [
        {"number": 4, "due_on": "2027-01-08T08:00:00Z", "created_at": "2026-11-06T00:00:00Z"},
        {"number": 9, "due_on": None, "created_at": "2026-11-06T00:00:00Z"},
        {"number": 3, "due_on": "2027-01-03T08:00:00Z", "created_at": "2026-11-06T00:00:00Z"},
    ]
    assert bs.schedule(ms) == {3: ("2026-11-06", "2027-01-03"), 4: ("2027-01-03", "2027-01-08")}


def test_outside_prs_stay_off_the_board() -> None:
    assert not bs.is_ours(item(is_pr=True, association="CONTRIBUTOR"))
    assert bs.is_ours(item(association="CONTRIBUTOR"))


def test_every_blocked_label_maps_to_a_field_option() -> None:
    assert set(bs.BLOCKED.values()) == set(bs.FIELDS["Blocked reason"])
