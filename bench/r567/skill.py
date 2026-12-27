"""The Yan Agent arm's default prompt is `yan skill` (R289, R1499, #4151): its prose is the primer
and its fenced examples are the canonical 5-shot set (21.3). `split` takes it apart the way
`yan agent` joins a primer and its shots (`system_prompt` in crates/yan-cli/src/agent.rs), so the
0-shot arm (the prose) and a named primer's shots (the examples) come from the same text.
"""

import pathlib
import re
import subprocess

EXAMPLES = "\n\nExamples:"
SOURCE = pathlib.Path(__file__).resolve().parents[2] / "crates" / "yan-cli" / "skill.md"


def read(yan: str) -> str:
    """What the toolchain under test ships: `yan skill`."""
    return subprocess.run([yan, "skill"], capture_output=True, encoding="utf-8", check=True).stdout


def join(primer: str, shots: list[str]) -> str:
    """The system prompt `yan agent --primer F --shots DIR` builds from F and the files of DIR."""
    return primer + EXAMPLES + "".join(f"\n\n```yag\n{s}```" for s in shots)


def split(text: str) -> tuple[str, list[str]]:
    """The prose and the examples of a skill. Fails unless they join back to the same bytes."""
    prose, sep, rest = text.partition(EXAMPLES)
    examples = re.findall(r"\n\n```yag\n(.*?)```", rest, re.S)
    if not sep or join(prose, examples) + "\n" != text:
        raise ValueError("the skill is not prose, an Examples: line and ```yag fences")
    return prose, examples
