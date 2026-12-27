"""r567 prompts: a hidden test passing `&v` needs the `var` the prompt signature shows (#3565)."""

import re
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "r567"))

import hard  # noqa: E402
import hard_yn  # noqa: E402


def params(sig: str) -> list[str]:
    return [p.strip() for p in sig.split(",") if p.strip()]


class VarModes(unittest.TestCase):
    def test_the_prompt_shows_every_var_the_reference_declares(self):
        arms = ({h.id: h for h in hard.TASKS}, hard_yn.YN)
        for tasks in arms:
            for k, t in tasks.items():
                m = re.search(r"Function: (\w+)\((.*?)\)", t.prompt)
                if m is None:
                    continue
                name, sig = m.groups()
                ref = re.search(r"\b" + name + r"\((.*?)\)", t.ref)
                want = [p for p in params(ref.group(1)) if p.startswith("var ")]
                with self.subTest(k):
                    self.assertEqual([p for p in params(sig) if p.startswith("var ")], want)


if __name__ == "__main__":
    unittest.main()
