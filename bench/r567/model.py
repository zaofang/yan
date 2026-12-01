"""Model adapter for the R567 harness.

As a program it is the `cmd:` adapter of `yan agent`: one JSON line per turn on stdin,
{"system", "messages", "max_tokens"}, and one line on stdout:
{"text", "usage", "model"} or {"error"}.
As a module it gives the harness the same call for the typed-Python arm.

Models (the SPEC argument):
  claude:MODEL        the `claude -p` CLI, billed to the session's Anthropic credits; no key needed
  anthropic:MODEL     the Messages API with ANTHROPIC_API_KEY; usage is the provider's own count
  compat:URL#MODEL    an OpenAI-compatible server (llama.cpp, vLLM); applies the GBNF grammar in
                      $R567_GRAMMAR, which the harness sets for constrained runs
  fireworks:accounts/fireworks/models/M  Fireworks (FIREWORKS_API_KEY); same ledger as openrouter.
  openrouter:VENDOR/MODEL  OpenRouter with OPENROUTER_API_KEY. Each call appends its cost to
                      $R567_LEDGER; calls stop once the ledger reaches $R567_CAP_USD (default 19).
                      Applies $R567_GRAMMAR through response_format type grammar (Fireworks models)
  With $R567_ENGINE (the yag_decode server), fireworks: masks each token with the layout-aware
  engine instead (constrain.py); the harness sets it for --decoding engine.
  oracle:DIR[?wrong]  scripted replies from DIR/NAME.yag and DIR/NAME.py, for dry runs (no network)

usage: python model.py SPEC
"""

import json
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request

import constrain

Usage = dict[str, int]
SEP = "    # ---\n"  # in an oracle file: the spec part above, the body part below
# Reply cap under a grammar or the engine (#2021 item 10). In the 2026-11-28 and 2026-11-29
# Fireworks runs every reply below the 16,000 cap had at most 583 tokens, and every reply above
# 449 under a constraint was a loop that ran to the cap. 2048 keeps 3.5 times the longest reply.
CONSTRAINED_MAX_TOKENS = 2048


def capped(max_tokens: int, constrained: object) -> int:
    return min(max_tokens, CONSTRAINED_MAX_TOKENS) if constrained else max_tokens


def transcript(msgs: list[dict]) -> str:
    if len(msgs) == 1:
        return msgs[0]["content"]
    turns = [f"<{m['role']}>\n{m['content']}\n</{m['role']}>" for m in msgs]
    return "Conversation so far:\n\n" + "\n\n".join(turns) + "\n\nReply to the last user turn."


class ClaudeCode:
    """One conversation through the Claude Code CLI. Tools, MCP, settings and CLAUDE.md are off;
    turns after the first resume the CLI session and send only the newest user message."""

    def __init__(self, model: str):
        self.model, self.sid, self.sent = model, None, 0
        self.cwd = tempfile.mkdtemp(prefix="r567-claude-")

    def __call__(self, system: str, msgs: list[dict], max_tokens: int) -> dict:
        if self.sid and len(msgs) == self.sent + 2:
            prompt, resume = msgs[-1]["content"], ["--resume", self.sid]
        else:
            prompt, resume = transcript(msgs), []
        cmd = [
            "claude", "-p", "--model", self.model, "--system-prompt", system, "--tools", "",
            "--strict-mcp-config", "--setting-sources", "", "--disable-slash-commands",
            "--output-format", "json", *resume, prompt,
        ]  # fmt: skip
        env = {**os.environ, "CLAUDE_CODE_MAX_OUTPUT_TOKENS": str(max_tokens)}
        p = subprocess.run(
            cmd, cwd=self.cwd, env=env, capture_output=True, text=True, timeout=900, check=False
        )
        if not p.stdout.strip():
            raise RuntimeError(f"claude exited {p.returncode}: {p.stderr.strip()[:300]}")
        r = json.loads(p.stdout)
        if r.get("is_error"):
            raise RuntimeError(r.get("result") or p.stderr)
        self.sid, self.sent = r["session_id"], len(msgs)
        u = r["usage"]
        tin = u["input_tokens"] + u.get("cache_creation_input_tokens", 0)
        tin += u.get("cache_read_input_tokens", 0)
        think = (u.get("output_tokens_details") or {}).get("thinking_tokens", 0)
        usage = {"in": tin, "out": u["output_tokens"], "reasoning": think}
        return {"text": r["result"], "usage": usage, "model": self.model}


def post(url: str, body: dict, headers: dict[str, str]) -> dict:
    req = urllib.request.Request(
        url, json.dumps(body).encode(), {"content-type": "application/json", **headers}
    )
    with urllib.request.urlopen(req, timeout=900) as r:
        return json.load(r)


class Anthropic:
    def __init__(self, model: str):
        self.model, self.key = model, os.environ["ANTHROPIC_API_KEY"]

    def __call__(self, system: str, msgs: list[dict], max_tokens: int) -> dict:
        r = post(
            "https://api.anthropic.com/v1/messages",
            {"model": self.model, "max_tokens": max_tokens, "system": system, "messages": msgs},
            {"x-api-key": self.key, "anthropic-version": "2023-06-01"},
        )
        text = "".join(b["text"] for b in r["content"] if b["type"] == "text")
        u = r["usage"]
        tin = u["input_tokens"] + u.get("cache_creation_input_tokens", 0)
        tin += u.get("cache_read_input_tokens", 0)
        return {"text": text, "usage": {"in": tin, "out": u["output_tokens"], "reasoning": 0},
                "model": r.get("model", self.model)}  # fmt: skip


class Compat:
    """Chat completions on a local server. The grammar, when set, constrains the whole reply."""

    def __init__(self, spec: str, grammar_file: str | None = None):
        self.url, _, self.model = spec.partition("#")
        grammar_file = grammar_file or os.environ.get("R567_GRAMMAR")
        self.grammar = pathlib.Path(grammar_file).read_text() if grammar_file else None

    def __call__(self, system: str, msgs: list[dict], max_tokens: int) -> dict:
        body: dict = {
            "model": self.model, "max_tokens": capped(max_tokens, self.grammar), "temperature": 0,
            "messages": [{"role": "system", "content": system}, *msgs],
        }  # fmt: skip
        if self.grammar:
            body["grammar"] = self.grammar
        r = post(self.url.rstrip("/") + "/v1/chat/completions", body, {})
        u = r["usage"]
        reasoning = (u.get("completion_tokens_details") or {}).get("reasoning_tokens", 0)
        return {
            "text": r["choices"][0]["message"]["content"] or "",
            "usage": {
                "in": u["prompt_tokens"],
                "out": u["completion_tokens"],
                "reasoning": reasoning,
            },
            "model": self.model,
        }


class OpenRouter:
    """With a grammar, the request sends response_format type grammar and pins the provider named in
    $R567_PROVIDER (default fireworks) with require_parameters, so an endpoint that ignores the
    grammar fails the call instead of answering unconstrained."""

    def __init__(self, model: str, grammar_file: str | None = None):
        self.model, self.key = model, os.environ["OPENROUTER_API_KEY"]
        grammar_file = grammar_file or os.environ.get("R567_GRAMMAR")
        self.grammar = pathlib.Path(grammar_file).read_text() if grammar_file else None
        self.provider = os.environ.get("R567_PROVIDER", "fireworks")
        self.ledger = pathlib.Path(os.environ.get("R567_LEDGER", "openrouter-ledger.jsonl"))
        self.cap = float(os.environ.get("R567_CAP_USD", "19"))
        self.temperature = float(os.environ.get("R567_TEMPERATURE", "0.3"))

    def spent(self) -> float:
        if not self.ledger.exists():
            return 0.0
        return sum(json.loads(line)["cost"] for line in self.ledger.read_text().splitlines())

    @staticmethod
    def post_retry(url: str, body: dict, headers: dict[str, str]) -> dict:
        for attempt in range(7):  # rate limits and dropped connections are not model failures
            try:
                return post(url, body, headers)
            except urllib.error.HTTPError as e:
                if e.code not in (429, 500, 502, 503, 504) or attempt == 6:
                    raise
            except ConnectionError, TimeoutError, urllib.error.URLError:
                if attempt == 6:
                    raise
            time.sleep(min(60, 2 ** (attempt + 1)) * (0.5 + random.random()))
        raise AssertionError

    def __call__(self, system: str, msgs: list[dict], max_tokens: int) -> dict:
        if self.spent() >= self.cap:
            raise RuntimeError(f"spend cap ${self.cap} reached")
        t0 = time.time()
        body: dict = {
            "model": self.model, "max_tokens": capped(max_tokens, self.grammar),
            "temperature": self.temperature,
            "messages": [{"role": "system", "content": system}, *msgs],
            "usage": {"include": True},
        }  # fmt: skip
        if self.grammar:
            body["response_format"] = {"type": "grammar", "grammar": self.grammar}
            body["provider"] = {"only": [self.provider], "require_parameters": True,
                                "allow_fallbacks": False}  # fmt: skip
        r = self.post_retry(
            "https://openrouter.ai/api/v1/chat/completions",
            body,
            {"authorization": f"Bearer {self.key}"},
        )
        if "choices" not in r:
            raise RuntimeError(f"openrouter: {json.dumps(r.get('error', r))[:300]}")
        u = r["usage"]
        reasoning = (u.get("completion_tokens_details") or {}).get("reasoning_tokens", 0)
        row = {"model": self.model, "in": u["prompt_tokens"], "out": u["completion_tokens"],
               "reasoning": reasoning, "cost": u.get("cost") or 0.0,
               "secs": round(time.time() - t0, 2),
               "finish": r["choices"][0].get("finish_reason")}  # fmt: skip
        with self.ledger.open("a") as f:
            f.write(json.dumps(row) + "\n")
        text = r["choices"][0]["message"].get("content") or ""
        return {"text": text, "usage": {"in": row["in"], "out": row["out"], "reasoning": reasoning},
                "model": self.model}  # fmt: skip


class Oracle:
    """Replays a stored solution. `wrong` fails every body with an off-by-one result."""

    def __init__(self, spec: str):
        d, _, flag = spec.partition("?")
        self.dir, self.wrong = pathlib.Path(d), flag == "wrong"

    def __call__(self, system: str, msgs: list[dict], max_tokens: int) -> dict:
        first = msgs[0]["content"]
        name = re.search(r"Function: (\w+)\(", first)
        if name is None:
            raise RuntimeError("no `Function:` line in the task")
        py = system.startswith("You write typed Python")
        path = self.dir / f"{name.group(1)}.{'py' if py else 'yag'}"
        if not path.exists():
            raise RuntimeError(f"no oracle file {path}")
        parts = path.read_text().split(SEP)  # yag: spec, body. py: def and docstring, body, tests
        spec_phase = not any("Phase 2" in m["content"] for m in msgs)
        body = "    ...\n" if spec_phase else parts[1]
        if self.wrong and not spec_phase:
            body = re.sub(r"return (.+)", r"return \1 + 1", body, count=1)
        fence = "python" if py else "yag"
        reply = parts[0] + body + ("\n\n" + parts[2] if py else "")
        words = len(reply.split())
        usage = {"in": len(system.split()) + sum(len(m["content"].split()) for m in msgs),
                 "out": words, "reasoning": 0}  # fmt: skip
        return {"text": f"```{fence}\n{reply}```", "usage": usage, "model": "oracle"}


class Fireworks(OpenRouter):
    """Fireworks' own API, which applies response_format grammar. Cost is estimated from list prices
    ($R567_PRICE_IN, $R567_PRICE_OUT per token) because the response carries none."""

    def __init__(self, model: str, grammar_file: str | None = None):
        super().__init__(model, grammar_file)
        self.key = os.environ["FIREWORKS_API_KEY"]
        self.price_in = float(os.environ.get("R567_PRICE_IN", "3e-7"))
        self.price_out = float(os.environ.get("R567_PRICE_OUT", "1.2e-6"))

    def __call__(self, system: str, msgs: list[dict], max_tokens: int) -> dict:
        if self.spent() >= self.cap:
            raise RuntimeError(f"spend cap ${self.cap} reached")
        t0 = time.time()
        body: dict = {
            "model": self.model, "max_tokens": capped(max_tokens, self.grammar),
            "temperature": self.temperature,
            "messages": [{"role": "system", "content": system}, *msgs],
        }  # fmt: skip
        if os.environ.get("R567_FW_THINK") != "1":  # thinking-only models (GLM-5.3) reject "none"
            body["reasoning_effort"] = "none"  # else the grammar binds the thinking channel
        if self.grammar:
            body["response_format"] = {"type": "grammar", "grammar": self.grammar}
        r = self.post_retry(
            "https://api.fireworks.ai/inference/v1/chat/completions",
            body,
            {"authorization": f"Bearer {self.key}"},
        )
        if "choices" not in r:
            raise RuntimeError(f"fireworks: {json.dumps(r.get('error', r))[:300]}")
        u = r["usage"]
        reasoning = (u.get("completion_tokens_details") or {}).get("reasoning_tokens", 0)
        cost = u["prompt_tokens"] * self.price_in + u["completion_tokens"] * self.price_out
        row = {"model": self.model, "in": u["prompt_tokens"], "out": u["completion_tokens"],
               "reasoning": reasoning, "cost": cost, "secs": round(time.time() - t0, 2),
               "finish": r["choices"][0].get("finish_reason")}  # fmt: skip
        with self.ledger.open("a") as f:
            f.write(json.dumps(row) + "\n")
        text = r["choices"][0]["message"].get("content") or ""
        return {"text": text, "usage": {"in": row["in"], "out": row["out"], "reasoning": reasoning},
                "model": self.model}  # fmt: skip


class FireworksEngine(Fireworks):
    """Fireworks with the layout-aware engine as the sampler's mask (constrain.py). The chat
    endpoint renders the prompt once; every continuation is a completions call on token ids, so a
    token the engine rejects is replaced and the reply goes on from there. `usage.in` is the
    rendered prompt, what a server applying the mask itself would read; the ledger has every
    call."""

    API = "https://api.fireworks.ai/inference/v1/"

    def __init__(self, model: str, engine: str):
        super().__init__(model, None)
        self.engine = constrain.Engine(engine)

    def log(self, tin: int, tout: int, t0: float, finish: str | None, **more: int) -> None:
        cost = tin * self.price_in + tout * self.price_out
        row = {"model": self.model, "in": tin, "out": tout, "reasoning": 0, "cost": cost,
               "secs": round(time.time() - t0, 2), "finish": finish, **more}  # fmt: skip
        with self.ledger.open("a") as f:
            f.write(json.dumps(row) + "\n")

    def stream(self, prompt: list[int], limit: int, banned: list[int]) -> constrain.Tokens:
        """The model's next tokens after `prompt`, each with its five likeliest alternatives."""
        if self.spent() >= self.cap:
            raise RuntimeError(f"spend cap ${self.cap} reached")
        body = {"model": self.model, "prompt": prompt, "max_tokens": limit, "stream": True,
                "temperature": self.temperature, "logprobs": True, "top_logprobs": 5,
                "logit_bias": {str(i): -100 for i in banned}}  # fmt: skip
        headers = {"authorization": f"Bearer {self.key}", "content-type": "application/json"}
        req = urllib.request.Request(self.API + "completions", json.dumps(body).encode(), headers)
        t0, seen, usage, finish = time.time(), 0, None, None

        def text(e: dict) -> bytes:
            return bytes(e.get("bytes") or [])

        try:
            with urllib.request.urlopen(req, timeout=900) as r:
                for line in r:
                    if not line.startswith(b"data: {"):
                        continue
                    chunk = json.loads(line[6:])
                    usage = chunk.get("usage") or usage
                    for choice in chunk["choices"]:
                        finish = choice.get("finish_reason") or finish
                        for e in (choice.get("logprobs") or {}).get("content") or []:
                            seen += 1
                            alts = [(a["token_id"], text(a)) for a in e["top_logprobs"]]
                            yield e["token_id"], text(e), alts
        finally:  # a stream cut at a rejected token carries no usage
            u = usage or {"prompt_tokens": len(prompt), "completion_tokens": seen}
            self.log(u["prompt_tokens"], u["completion_tokens"], t0, finish or "cut")

    def __call__(self, system: str, msgs: list[dict], max_tokens: int) -> dict:
        if self.spent() >= self.cap:
            raise RuntimeError(f"spend cap ${self.cap} reached")
        t0 = time.time()
        body = {"model": self.model, "max_tokens": 1, "reasoning_effort": "none",
                "messages": [{"role": "system", "content": system}, *msgs],
                "raw_output": True}  # fmt: skip
        r = self.post_retry(
            self.API + "chat/completions", body, {"authorization": f"Bearer {self.key}"}
        )
        if "choices" not in r:
            raise RuntimeError(f"fireworks: {json.dumps(r.get('error', r))[:300]}")
        prompt = r["choices"][0]["raw_output"]["prompt_token_ids"]
        self.log(r["usage"]["prompt_tokens"], r["usage"]["completion_tokens"], t0, "render")
        limit = capped(max_tokens, True)
        reply, ids, replaced = constrain.guided(
            self.engine, lambda ids, banned: self.stream(prompt + ids, limit, banned), limit
        )
        self.log(0, 0, t0, "reply", tokens=len(ids), replaced=replaced)  # no cost: a summary row
        return {"text": reply, "usage": {"in": len(prompt), "out": len(ids), "reasoning": 0},
                "model": self.model}  # fmt: skip


def make(spec: str, grammar_file: str | None = None):
    vendor, _, rest = spec.partition(":")
    if vendor == "fireworks" and os.environ.get("R567_ENGINE"):
        return FireworksEngine(rest, os.environ["R567_ENGINE"])
    if vendor in ("compat", "openrouter", "fireworks"):
        classes = {"compat": Compat, "openrouter": OpenRouter, "fireworks": Fireworks}
        return classes[vendor](rest, grammar_file)
    return {
        "claude": ClaudeCode,
        "anthropic": Anthropic,
        "oracle": Oracle,
    }[vendor](rest)


def main() -> None:
    chat = make(sys.argv[1])
    for line in sys.stdin:
        req = json.loads(line)
        try:
            out = chat(req["system"], req["messages"], req["max_tokens"])
        except Exception as e:  # reported to the loop, which fails the run
            out = {"error": repr(e)}
        print(json.dumps(out), flush=True)


if __name__ == "__main__":
    main()
