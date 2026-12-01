"""S5 inputs: deterministic text for the lexer and CSV programs (seeded, not committed)."""

import random
import sys
from pathlib import Path

SEED = 20261201
PUNCT = "+-*/=(){};,<>"
CITIES = [
    "amsterdam",
    "athens",
    "austin",
    "bangkok",
    "beijing",
    "berlin",
    "bogota",
    "boston",
    "cairo",
    "chicago",
    "dakar",
    "delhi",
    "denver",
    "dubai",
    "dublin",
    "geneva",
    "hanoi",
    "havana",
    "istanbul",
    "jakarta",
    "kyiv",
    "lagos",
    "lima",
    "lisbon",
    "london",
    "madrid",
    "manila",
    "miami",
    "milan",
    "moscow",
    "mumbai",
    "nairobi",
    "oslo",
    "paris",
    "porto",
    "quito",
    "recife",
    "rome",
    "santiago",
    "seoul",
]
TAGS = ["new", "used", "refurb", "promo", "bulk", "retail", "export", "gift"]


def word(r: random.Random, lo: int, hi: int) -> str:
    return "".join(r.choice("abcdefghijklmnopqrstuvwxyz") for _ in range(r.randint(lo, hi)))


def lex_text(n_bytes: int) -> str:
    r = random.Random(SEED)
    vocab = [word(r, 1, 3) + r.choice(["", "_", "x"]) + word(r, 0, 6) for _ in range(3000)]
    out: list[str] = []
    size = 0
    col = 0
    while size < n_bytes:
        p = r.random()
        if p < 0.5:
            t = r.choice(vocab)
        elif p < 0.65:
            t = str(r.randint(0, 99999))
        else:
            t = r.choice(PUNCT)
        sep = "\n" if col > 70 else " "
        col = 0 if sep == "\n" else col + len(t) + 1
        out.append(t)
        out.append(sep)
        size += len(t) + 1
    return "".join(out)


def csv_text(n_rows: int) -> str:
    r = random.Random(SEED + 1)
    lines = ["id,name,city,qty,price,tag"]
    for i in range(n_rows):
        lines.append(
            f"{i},{word(r, 4, 10)},{r.choice(CITIES)},{r.randint(1, 100)},"
            f"{r.randint(100, 99999)},{r.choice(TAGS)}"
        )
    return "\n".join(lines) + "\n"


def main(out_dir: Path, scale: float = 1.0) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "lex.txt").write_text(lex_text(int(1_000_000 * scale)))
    (out_dir / "data.csv").write_text(csv_text(int(60_000 * scale)))


if __name__ == "__main__":
    main(
        Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "data",
        float(sys.argv[2]) if len(sys.argv) > 2 else 1.0,
    )
