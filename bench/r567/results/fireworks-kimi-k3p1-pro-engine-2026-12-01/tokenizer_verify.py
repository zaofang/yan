import json, os, sys, urllib.request
from tokenizers import Tokenizer
tok = Tokenizer.from_file(sys.argv[1])
code = open("bench/r567/shots/" + sorted(os.listdir("bench/r567/shots"))[0]).read()
texts = [code, "def f(x: int) -> list[int]:\n    \"\"\"Doc 'it's' 123456 ünï 你好.\"\"\"\n\n\n    return [x  +  1]\t\n", open("bench/r567/primer.md").read()[:3000]]
bad = 0
for t in texts:
    body = {"model": "accounts/fireworks/models/kimi-k3p1-pro", "max_tokens": 1, "reasoning_effort": "none",
            "raw_output": True, "messages": [{"role": "user", "content": t}]}
    req = urllib.request.Request("https://api.fireworks.ai/inference/v1/chat/completions", json.dumps(body).encode(),
        {"authorization": "Bearer " + os.environ["FIREWORKS_API_KEY"], "content-type": "application/json"})
    ro = json.load(urllib.request.urlopen(req, timeout=60))["choices"][0]["raw_output"]
    mine = tok.encode(ro["pretok_prompt_fragments"] if isinstance(ro["pretok_prompt_fragments"], str) else "".join(ro["pretok_prompt_fragments"]), add_special_tokens=False).ids
    ok = mine == ro["prompt_token_ids"]
    bad += not ok
    print(len(mine), len(ro["prompt_token_ids"]), "match" if ok else "DIFF")
    if not ok:
        d = next(i for i, (a, b) in enumerate(zip(mine, ro["prompt_token_ids"])) if a != b)
        print(d, mine[d-2:d+3], ro["prompt_token_ids"][d-2:d+3])
sys.exit(bad)
