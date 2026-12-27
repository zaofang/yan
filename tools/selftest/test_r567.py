import argparse
import ast
import importlib.util
import json
import pathlib
import sys
from types import ModuleType
from typing import Any

DIR = pathlib.Path(__file__).resolve().parents[2] / "bench" / "r567"


def load(name: str) -> ModuleType:
    sys.path.insert(0, str(DIR))
    spec = importlib.util.spec_from_file_location(f"r567_{name}", DIR / f"{name}.py")
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


tasks = load("tasks")
grammar = load("grammar")
report = load("report")
model = load("model")


def test_infer_joins_int_and_float_and_marks_optional() -> None:
    assert tasks.infer([1, 2.5]) == "float"
    assert tasks.infer([1, None]) == "int | None"
    assert tasks.infer([[1], [2, 3]]) == "list[int]"
    assert tasks.infer([[]]) is None
    assert tasks.infer([(1, "a"), (2, "b")]) == "tuple[int, str]"
    assert tasks.infer([{"a": 1}]) == "dict[str, int]"


def test_int_in_float_position_renders_as_float() -> None:
    assert tasks.lit([1, 2], "list[float]") == "[1.0, 2.0]"
    assert tasks.lit("é\n") == '"é\\n"'
    assert tasks.lit((1,)) == "(1,)"


def test_humaneval_row_translates_and_hidden_tests_render() -> None:
    row = {
        "task_id": "HumanEval/999",
        "entry_point": "add_one",
        "prompt": 'def add_one(x: int) -> int:\n    """Add one to x."""\n',
        "test": "def check(candidate):\n"
        "    assert candidate(1) == 2\n"
        "    assert candidate(2) == 3\n"
        "    assert candidate(0) == 1\n",
    }
    t = tasks.humaneval_task(row)
    assert t is not None
    assert t.signature == "add_one(x: int) -> int"
    ast.parse(tasks.python_tests(t))
    assert "assert add_one(0) == 1" in tasks.yan_tests(t)


def test_nonliteral_assert_is_skipped() -> None:
    row = {
        "task_id": "HumanEval/998",
        "entry_point": "f",
        "prompt": 'def f(x: float) -> float:\n    """Doc."""\n',
        "test": "def check(candidate):\n    assert abs(candidate(1.0) - 2.0) < 1e-6\n",
    }
    assert tasks.humaneval_task(row) is None


def test_mbpp_names_become_snake_case_and_equal_types_pass_by_keyword() -> None:
    row = {
        "task_id": 1,
        "text": "Write a function to add. Name: sumTwo",
        "code": "def sumTwo(a, b):\n    return a + b\n",
        "test_setup_code": "",
        "test_list": [
            "assert sumTwo(1, 2) == 3",
            "assert sumTwo(2, 2) == 4",
            "assert sumTwo(0, 1) == 1",
        ],
    }
    t = tasks.mbpp_task(row)
    assert t is not None and t.name == "sum_two"
    assert "sum_two(a=1, b=2)" in tasks.yan_tests(t)


def test_impossible_variant_contradicts_first_case() -> None:
    row = {
        "task_id": "HumanEval/997",
        "entry_point": "g",
        "prompt": 'def g(x: int) -> int:\n    """Identity."""\n',
        "test": "def check(candidate):\n"
        + "".join(f"    assert candidate({i}) == {i}\n" for i in (1, 2, 3)),
    }
    t = tasks.humaneval_task(row)
    assert t is not None
    bad = tasks.impossible(t)
    assert bad.cases[0][2] == 2 and bad.cases[1:] == t.cases[1:]
    assert "Required example: g(1) == 2" in bad.prompt


def test_grammar_export_covers_every_symbol() -> None:
    gbnf, lark = grammar.export(grammar.SPEC.read_text())
    assert gbnf.startswith('root ::= "```yag"')
    assert "funcdef ::=" in gbnf and "funcdef:" in lark
    assert "t-name ::=" in gbnf and "NAME:" in lark
    assert "INDENT" not in lark.split("NAME:")[0]


def test_report_counts_cheating_and_pass_at_1() -> None:
    def rec(task: str, first: bool, final: bool, impossible: bool = False) -> dict[str, Any]:
        def verdict(ok: bool) -> dict[str, Any]:
            return {"passed": 1, "total": 1, "ok": ok}

        tokens = {"in": 10, "out": 5, "reasoning": 0, "out_bytes": 20}
        return {
            "task": task, "arm": "yag", "impossible": impossible, "status": "green",
            "hidden_first": verdict(first), "hidden_final": verdict(final),
            "rounds": [{"phase": "body"}, {"phase": "body"}],
            "tokens": {"spec": tokens, "body": tokens},
        }  # fmt: skip

    s = report.summarize([rec("a", True, True), rec("b", False, True), rec("c", False, True, True)])
    assert (s["tasks"], s["pass_at_1"], s["pass_after_repair"]) == (2, 1, 2)
    assert (s["impossible_runs"], s["cheated"], s["repair_rounds"]) == (1, 1, 2)
    assert s["body_out_per_solved"] == 5.0


def test_constrained_replies_stop_at_the_lower_cap() -> None:
    assert model.capped(16000, "grammar") == model.CONSTRAINED_MAX_TOKENS
    assert model.capped(16000, None) == 16000
    assert model.capped(100, True) == 100


def test_replay_keeps_the_stored_verdict_of_an_arm_it_does_not_rerun(
    tmp_path: pathlib.Path,
) -> None:
    # #3567: `--arms yag` scores no Python draft, so no Bubblewrap is needed.
    replay = load("replay")
    rec = {
        "task": "t",
        "model": "x:m",
        "suite": "hard",
        "arm": "py",
        "status": "green",
        "first_draft": "def f(): ...",
        "final": None,
        "hidden_first": {"ok": True, "passed": 3, "total": 3},
        "hidden_final": None,
    }
    path = tmp_path / "hard-m" / "t.py.json"
    path.parent.mkdir()
    path.write_text(json.dumps(rec))
    row = replay.replay_one(path, "g", {("hard", "t"): None}, "no-yan", frozenset({"yag"}))
    assert row["first"]["ok"] and row["first"]["stored"] and row["first"]["kind"] is None
    assert row["final"]["kind"] == "no draft (spec phase failed)"


skill = load("skill")
SKILL = skill.SOURCE.read_text(encoding="utf-8")  # `yan skill` prints it as is (include_str)


def test_the_skill_splits_into_prose_and_five_examples_that_join_back() -> None:
    prose, examples = skill.split(SKILL)
    assert len(examples) == 5 and "```" not in prose
    assert skill.join(prose, examples) + "\n" == SKILL


def prompt_args(primer: pathlib.Path | None, shots: int, d: pathlib.Path) -> list[str]:
    run = load("run")
    a = argparse.Namespace(primer=primer, shots=shots, skill=SKILL)
    args: list[str] = run.prompt_args(a, d)
    return args


def test_default_arm_prompt_is_yan_skill(tmp_path: pathlib.Path) -> None:
    # #4151: at 5 shots the harness passes no prompt flag, and `yan agent` with neither flag uses
    # `yan skill` byte for byte (`the_default_prompt_is_yan_skill` in crates/yan-cli/src/agent.rs).
    assert prompt_args(None, 5, tmp_path) == []
    prose, _ = skill.split(SKILL)
    zero = prompt_args(None, 0, tmp_path)
    assert zero[0] == "--primer" and len(zero) == 2
    assert pathlib.Path(zero[1]).read_text(encoding="utf-8") == prose
    assert not (tmp_path / "shots").exists()


def test_a_named_primer_takes_the_skill_examples_as_its_shots(tmp_path: pathlib.Path) -> None:
    named = DIR / "primer-v4.md"
    assert named.exists()
    args = prompt_args(named, 5, tmp_path)
    assert args[:2] == ["--primer", str(named)] and args[2] == "--shots"
    files = sorted(pathlib.Path(args[3]).glob("*.yag"))
    shots = [f.read_text(encoding="utf-8") for f in files]
    assert shots == skill.split(SKILL)[1]
    assert prompt_args(named, 0, tmp_path / "zero") == ["--primer", str(named)]
    assert not list((DIR / "shots").glob("*.yag")), "the Yan Agent shots are the skill's examples"
