// Runs every example of the page on `yan.wasm` through `worker.js`, as the page does.
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import { runInNewContext } from "node:vm";

const file = (name) => new URL(`./${name}`, import.meta.url);
const text = (name) => readFileSync(file(name), "utf8");
const examples = runInNewContext(`${text("examples.js")}\nEXAMPLES;`, {});

function worker() {
  let answer;
  const scope = {
    TextEncoder, TextDecoder, WebAssembly, performance, crypto, console,
    fetch: async () => ({ arrayBuffer: async () => readFileSync(file("yan.wasm")) }),
    postMessage: (m) => answer(m),
  };
  runInNewContext(text("worker.js"), scope);
  return (op, head, src) => new Promise((done) => {
    answer = done;
    scope.onmessage({ data: { id: 0, op, head, src } });
  });
}

for (const { name, surface, source } of examples) {
  test(`${name} runs`, { skip: !existsSync(file("yan.wasm")) }, async () => {
    const ask = worker();
    const shown = await ask("view", surface, source);
    assert.ok(shown.ok, shown.trap);
    const ran = await ask("run", surface, source);
    assert.ok(ran.ok, ran.trap);
    assert.equal(ran.ok.status, 0, JSON.stringify(ran.ok));
  });
}
