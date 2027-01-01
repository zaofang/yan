"""The texts that `json` and `lexer` read, each made from a size and a seed."""

import json
import random

PUNCT = "+-*/=(){};,<>"
SKU = "abcdefghijklmnopqrstuvwxyz0123456789"


def item(r: random.Random) -> dict[str, str | int | float]:
    sku = "".join(r.choices(SKU, k=8))
    return {"sku": sku, "qty": r.randrange(1, 20), "price": r.randrange(1, 99_999) / 100}


def requests(n: int, seed: int) -> str:
    """`n` lines for `json`: two orders in three, a read in three, one line in a hundred broken."""
    r = random.Random(seed)
    lines = []
    for i in range(n):
        user = f"user{r.randrange(n // 20 + 1)}"
        if r.randrange(100) == 0:
            lines.append(f'{{"id": {i}, "op": "add", "user"')
            continue
        op = "add" if r.randrange(3) else "get"
        items = [item(r) for _ in range(r.randrange(1, 6))] if op == "add" else []
        lines.append(json.dumps({"id": i, "op": op, "user": user, "items": items}))
    return "\n".join(lines) + "\n"


def word(r: random.Random, low: int, high: int) -> str:
    return "".join(r.choices(SKU[:26], k=r.randint(low, high)))


def tokens(size: int, seed: int) -> str:
    """About `size` bytes for `lexer`: half names out of 3,000, then numbers and marks."""
    r = random.Random(seed)
    names = [word(r, 1, 3) + r.choice(["", "_", "x"]) + word(r, 0, 6) for _ in range(3000)]
    out = []
    length = col = 0
    while length < size:
        p = r.random()
        if p < 0.5:
            t = r.choice(names)
        elif p < 0.65:
            t = str(r.randrange(100_000))
        else:
            t = r.choice(PUNCT)
        col = 0 if col > 70 else col + len(t) + 1
        out.append(t + (" " if col else "\n"))
        length += len(t) + 1
    return "".join(out)
