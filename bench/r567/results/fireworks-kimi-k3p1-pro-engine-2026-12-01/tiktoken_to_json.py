"""Convert a tiktoken BPE file to a byte-level tokenizer.json that constrain.py can read.

usage: uv run --with tokenizers python tiktoken_to_json.py \
    TIKTOKEN_MODEL TOKENIZER_CONFIG OUT PAT_FILE
  PAT_FILE holds the tokenizer's split regex. Merges are rebuilt from the ranks: every split of a
  token into two vocabulary entries is a merge, in the token's rank order, as tiktoken merges any
  such pair.
"""

import base64
import json
import pathlib
import sys

from tokenizers import Regex, Tokenizer, decoders, pre_tokenizers
from tokenizers.models import BPE

printable = [*range(33, 127), *range(161, 173), *range(174, 256)]
rest = [b for b in range(256) if b not in printable]
CHAR = {b: chr(b) for b in printable} | {b: chr(256 + n) for n, b in enumerate(rest)}


def text(b: bytes) -> str:
    return "".join(CHAR[x] for x in b)


def main(model: str, config: str, out: str, pat_file: str) -> None:
    ranks = {}
    for line in pathlib.Path(model).read_text().splitlines():
        tok, rank = line.split()
        ranks[base64.b64decode(tok)] = int(rank)
    merges = []
    for tok, _ in sorted(ranks.items(), key=lambda kv: kv[1]):
        if len(tok) == 1:
            continue
        for a, b in ((tok[:i], tok[i:]) for i in range(1, len(tok))):
            if a in ranks and b in ranks:
                merges.append((text(a), text(b)))
    vocab = {text(t): r for t, r in ranks.items()}
    tk = Tokenizer(BPE(vocab, merges, ignore_merges=True))
    pat = pathlib.Path(pat_file).read_text().rstrip("\n")
    tk.pre_tokenizer = pre_tokenizers.Sequence(
        [
            pre_tokenizers.Split(Regex(pat), "isolated", False),
            pre_tokenizers.ByteLevel(add_prefix_space=False, use_regex=False),
        ]
    )
    tk.decoder = decoders.ByteLevel()
    added = json.loads(pathlib.Path(config).read_text())["added_tokens_decoder"]
    tk.add_special_tokens([added[k]["content"] for k in sorted(added, key=int)])
    tk.save(out)


if __name__ == "__main__":
    main(*sys.argv[1:5])
