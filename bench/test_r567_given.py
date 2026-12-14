"""r567 Given items: a hidden run adds the ones a draft calls but does not define (#3565)."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "r567"))

import hard  # noqa: E402
import hard_py  # noqa: E402
import hard_yn  # noqa: E402

PROMPT = (
    "Sum the squares.\n\nGiven:\n\n"
    "from typing import Callable\n"
    "@dataclass\nclass P:\n    x: int\n"
    "def square(x: int) -> int:\n    return x * x\n\n"
    "Function: sum_squares(xs: list[int]) -> int"
)


class GivenMissing(unittest.TestCase):
    def test_every_reference_defines_its_given_items(self):
        arms = ({h.id: h for h in hard.TASKS}, hard_yn.YN, hard_py.PY)
        for tasks in arms:
            for k, t in tasks.items():
                with self.subTest(k):
                    self.assertEqual(hard.given_missing(t.prompt, t.ref), "")
        for k, t in hard_py.PY.items():
            with self.subTest(k):
                self.assertEqual(hard.with_given(t.prompt, t.ref), t.ref)

    def test_a_python_definition_inside_a_string_defines_nothing(self):
        draft = (
            "X = \"'''\"\n\ndef square(x):\n    return x * x\n\n"
            '"""\'\'\'"""\n\ndef sum_squares(xs):\n    return sum(square(x) for x in xs)\n'
        )
        self.assertIn("def square(x: int)", hard.given_missing(PROMPT, draft))
        match = "match 1:\n    case 1:\n        def square(x):\n            return x\n"
        for src in (draft, "if True:\n    def square(x):\n        return x\n", match):
            self.assertNotIn("def square(x: int)", hard.with_given(PROMPT, src))
        self.assertIn("def square(x: int)", hard.with_given(PROMPT, "square: object\n"))

    def test_only_a_repository_task_adds_given_items(self):
        first = hard.TASKS[0]
        self.assertIsNone(hard.given_prompt("humaneval", "HumanEval/0"))
        self.assertIsNone(hard.given_prompt("humaneval", first.id))
        self.assertEqual(hard.given_prompt("hard", first.id), first.prompt)

    def test_a_draft_the_parser_cannot_take_falls_back_to_text(self):
        deep = "x = " + "(" * 100000 + ")" * 100000 + "\n"
        self.assertIn("def square(x: int)", hard.with_given(PROMPT, deep))
        self.assertIn("def square(x: int)", hard.with_given(PROMPT, "x = 1\0\n"))

    def test_adds_only_what_the_draft_leaves_out(self):
        draft = (
            "@dataclass\nclass P:\n    x: int\n\n"
            "def sum_squares(xs):\n    return sum(square(x) for x in xs)\n"
        )
        self.assertEqual(
            hard.given_missing(PROMPT, draft),
            "\n\nfrom typing import Callable\n\ndef square(x: int) -> int:\n    return x * x\n",
        )

    def test_a_name_in_a_string_or_prose_defines_nothing(self):
        prompt = "Given:\n\ndef square(x: int) -> int:\n    return x * x\n\nFunction: f()"
        given = "\n\ndef square(x: int) -> int:\n    return x * x\n"
        for draft in (
            '"""Sums squares.\n\nsquare(x) returns x * x.\n"""\n\ndef f(): ...\n',
            '"""\ndef square(x): ...\n"""\ndef f(): ...\n',
            '"""An escaped delimiter: \\"""\ndef square(x): ...\n"""\ndef f(): ...\n',
        ):
            self.assertEqual(hard.given_missing(prompt, draft), given)

    def test_a_decorator_with_no_declaration_is_kept_as_written(self):
        prompt = "Given:\n\n@dataclass\n\nFunction: f()"
        self.assertEqual(hard.given_missing(prompt, "def f(): ...\n"), "\n\n@dataclass\n")
        self.assertEqual(hard.given_missing(prompt, "@dataclass\ndef f(): ...\n"), "")

    def test_a_visibility_prefix_still_defines_the_name(self):
        prompt = "Given:\n\nsquare(x: int) -> int = x * x\n\nFunction: f()"
        for vis in ("", "pub ", "pkg "):
            draft = f"{vis}square(x: int) -> int = x * x\n\nf() -> int = square(2)\n"
            self.assertEqual(hard.given_missing(prompt, draft), "")

    def test_an_unclosed_string_of_backslashes_does_not_backtrack(self):
        draft = '"""' + "\\" * 40 + "!\ndef square(x): ...\n"
        self.assertNotIn("def square", hard.given_missing(PROMPT, draft))

    def test_escaped_openers_after_an_unclosed_string_are_read_once(self):
        draft = '"""' + '\\"""' * 20000 + "\ndef square(x): ...\n"
        self.assertNotIn("def square", hard.given_missing(PROMPT, draft))

    def test_a_quote_in_a_comment_opens_no_string(self):
        for c in ("#", "--"):
            draft = f'{c} a """ quote\ndef square(x): ...\n\ndef f():\n    """Doc."""\n'
            self.assertNotIn("def square", hard.given_missing(PROMPT, draft))

    def test_a_missing_import_goes_before_a_repeated_decorated_class(self):
        prompt = (
            "Area.\n\nGiven:\n\nfrom dataclasses import dataclass\n\n"
            "@dataclass\nclass Rect:\n    w: int\n\nFunction: area(r: Rect) -> int"
        )
        draft = "@dataclass\nclass Rect:\n    w: int\n\ndef area(r): return r.w\n"
        src = hard.with_given(prompt, draft)
        self.assertTrue(src.startswith("from dataclasses import dataclass\n@dataclass"))
        exec(compile(src, "draft", "exec"), {})
        future = "from __future__ import annotations\n" + draft
        src = hard.with_given(prompt, future)
        self.assertTrue(src.startswith("from __future__ import annotations\nfrom dataclasses"))
        exec(compile(src, "draft", "exec"), {})
        for head in (
            "from __future__ import (\n    annotations,\n)\n",
            '"""Example:\nfrom __future__ import annotations\n"""\n',
        ):
            exec(compile(hard.with_given(prompt, head + draft), "draft", "exec"), {})

    def test_no_given_block(self):
        self.assertEqual(hard.given_missing("Function: f() -> int", "def f(): ..."), "")
        self.assertEqual(hard.given_missing(None, ""), "")


if __name__ == "__main__":
    unittest.main()
