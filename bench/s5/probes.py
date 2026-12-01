"""S5 probes: run each probes/*.yn through `yan check` and every backend; write probes.json."""

import json
import os
import subprocess
from pathlib import Path

S = Path(__file__).resolve().parent
YAN = os.environ.get("S5_YAN", "yan")


def run(cmd: list[str]) -> str:
    try:
        r = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=120,
            stdin=subprocess.DEVNULL,
            cwd=S / "probes",
        )
    except subprocess.TimeoutExpired:
        return "timeout after 120 s"
    lines = (r.stdout + r.stderr).strip().splitlines()
    return lines[0] if lines else ""


def main() -> None:
    out: dict[str, dict[str, str]] = {}
    for f in sorted((S / "probes").glob("*.yn")):
        what = f.read_text().splitlines()[0].removeprefix("-- probe: ")
        row = {"probe": what, "check": run([YAN, "check", f.name])}
        for be in ("interp", "cranelift", "machine"):
            row[be] = run([YAN, "run", "--backend", be, f.name])
        out[f.name] = row
        print(f.name, row["check"] or "clean", "|", row["interp"])
    (S / "probes.json").write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
