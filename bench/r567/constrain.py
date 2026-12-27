"""Constrained decoding with the layout-aware Yan Agent engine (crates/yan-yag/src/decode.rs).

The engine knows which texts start a fenced Yan Agent module: INDENT and DEDENT, reserved words,
name shapes and lines joined inside brackets, from the lexer and the 13.2 grammar themselves.
`Engine` talks to its line server. A sampler that sees logits takes `Engine.mask`, the set of
token ids that may come next. `guided` is for a hosted model that only reports each token with
its likeliest alternatives: a token outside the mask is replaced by the likeliest one inside.

usage: uv run --with tokenizers python bench/r567/constrain.py check TOKENIZER_JSON [ENGINE]
  walks the oracle solutions and the skill's examples token by token and fails if a mask lacks
  the next token
"""

import contextlib
import json
import pathlib
import subprocess
import sys
import time
from collections.abc import Callable, Iterator

import skill

HERE = pathlib.Path(__file__).parent
SERVER = HERE.parents[1] / "target/release/examples/yag_decode"
ROUNDS = 6  # rejected candidate sets before giving up on a position

# A model's next tokens: id, bytes, and the likeliest alternatives at that position. Bytes, as a
# byte-level token may hold part of a character.
Tokens = Iterator[tuple[int, bytes, list[tuple[int, bytes]]]]


class Engine:
    def __init__(self, server: str | pathlib.Path = SERVER):
        self.proc = subprocess.Popen(
            [str(server)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        )

    def ask(self, **req: object) -> dict:
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(json.dumps(req) + "\n")
        self.proc.stdin.flush()
        result = json.loads(self.proc.stdout.readline())
        if "error" in result:
            raise RuntimeError(result["error"])
        return result

    def vocab(self, tokens: list[bytes]) -> None:
        """The tokenizer's entries, by token id. An empty entry is never allowed."""
        self.ask(op="vocab", bytes=[t.hex() for t in tokens])

    def start(self, strict: bool = True) -> None:
        self.ask(op="start", strict=strict)

    def viable(self, data: bytes) -> bool:
        return self.ask(op="viable", bytes=data.hex())["viable"]

    def feed(self, data: bytes) -> tuple[int, bool]:
        """Bytes of `data` taken, and whether the reply is closed."""
        r = self.ask(op="feed", bytes=data.hex())
        return r["taken"], r["done"]

    def mask(self) -> tuple[list[int], bool]:
        """Token ids that may come next; when the reply is closed, only the end may."""
        r = self.ask(op="mask")
        return r["allowed"], r["done"]


def feed_token(engine: Engine, data: bytes) -> bool:
    taken, done = engine.feed(data)
    if taken != len(data):
        raise RuntimeError(f"decoder accepted {taken} of {len(data)} token bytes")
    return done


def guided(
    engine: Engine, stream: Callable[[list[int], list[int]], Tokens], max_tokens: int
) -> tuple[str, list[int], int]:
    """Decodes one fenced reply. `stream(ids, banned)` yields the model's tokens after `ids`, never
    one of `banned`. Stops at the closing fence or at `max_tokens`. Returns the reply, its token
    ids and how many of them replaced a token the model sampled outside the mask."""
    engine.start()
    ids: list[int] = []
    reply, banned, rounds, replaced = b"", [], 0, 0
    while len(ids) < max_tokens:
        pick = None
        for tid, text, alts in stream(ids, banned):
            if text and engine.viable(text):
                pick = (tid, text)
            else:  # outside the mask: the likeliest alternative inside it, else ask again
                viable = ((i, t) for i, t in alts if i != tid and t and engine.viable(t))
                pick = next(viable, None)
                banned += [tid, *(i for i, _ in alts)]
            if pick is None:
                rounds += 1
                break
            done = feed_token(engine, pick[1])
            ids.append(pick[0])
            reply += pick[1]
            replaced += bool(banned)
            if done:
                return reply.decode(errors="replace"), ids, replaced
            if banned:  # this stream was sampled past a rejected token, or under a ban list
                banned, rounds = [], 0
                break
        else:
            return reply.decode(errors="replace"), ids, replaced  # the stream ran out of tokens
        if rounds == ROUNDS:
            raise RuntimeError(
                f"no viable token among the model's top {len(banned)} after {reply!r}"
            )
    return reply.decode(errors="replace"), ids, replaced


def byte_level_vocab(tokenizer_json: pathlib.Path) -> list[bytes]:
    """The bytes of each id of a byte-level BPE tokenizer; empty for special entries."""
    model = json.loads(tokenizer_json.read_text())["model"]
    printable = [*range(33, 127), *range(161, 173), *range(174, 256)]
    rest = [b for b in range(256) if b not in printable]
    byte_of = {chr(b): b for b in printable} | {chr(256 + n): b for n, b in enumerate(rest)}
    out = [b""] * (max(model["vocab"].values()) + 1)
    for token, i in model["vocab"].items():
        with contextlib.suppress(KeyError):
            out[i] = bytes(byte_of[c] for c in token)
    return out


def check(tokenizer_json: pathlib.Path, server: pathlib.Path) -> None:
    from tokenizers import Tokenizer  # type: ignore[import-not-found]

    tok = Tokenizer.from_file(str(tokenizer_json))
    vocab = byte_level_vocab(tokenizer_json)
    engine = Engine(server)
    engine.vocab(vocab)
    oracle = [(f.name, f.read_text()) for f in sorted(HERE.glob("oracle/*.yag"))]
    _, examples = skill.split(skill.SOURCE.read_text())
    files = oracle + [(f"skill.md example {i}", e) for i, e in enumerate(examples, 1)]
    steps, secs, allowed_total, slowest = 0, 0.0, 0, 0.0
    for name, text in files:
        engine.start()
        ids = tok.encode(f"```yag\n{text}```", add_special_tokens=False).ids
        for n, i in enumerate(ids):
            t0 = time.perf_counter()
            allowed, done = engine.mask()
            dt = time.perf_counter() - t0
            steps, secs, slowest = steps + 1, secs + dt, max(slowest, dt)
            allowed_total += len(allowed)
            if done or i not in allowed:
                sys.exit(f"{name}: token {n} {vocab[i]!r} is outside the mask")
            feed_token(engine, vocab[i])
        if not engine.mask()[1]:
            sys.exit(f"{name}: the reply is not closed at its end")
    print(
        f"{len(files)} files, {steps} tokens, every next token inside its mask; "
        f"{allowed_total / steps:.0f} of {len(vocab)} ids allowed on average; "
        f"mask {1000 * secs / steps:.1f} ms mean, {1000 * slowest:.0f} ms worst"
    )


if __name__ == "__main__":
    if len(sys.argv) < 3 or sys.argv[1] != "check":
        sys.exit(__doc__)
    check(pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3]) if len(sys.argv) > 3 else SERVER)
