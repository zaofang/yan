// Runs the WebAssembly module of `tools/bare_leg.py` and prints what it left in its memory, as JSON.
import { readFileSync } from "node:fs";

const { instance } = await WebAssembly.instantiate(readFileSync(process.argv[2]), {});
let trap = null;
try {
  instance.exports._start();
} catch (e) {
  trap = String(e);
}
const memory = Buffer.from(instance.exports.memory.buffer);

// The record of kind `kind`, as `host.yn` starts one.
function record(kind) {
  const start = Buffer.alloc(16);
  start.writeBigUInt64LE(6510615555426900570n + kind);
  start.writeBigUInt64LE(11936128518282651045n - kind, 8);
  for (let at = memory.indexOf(start); at >= 0; at = memory.indexOf(start, at + 1)) {
    if (at % 16 === 0) {
      const size = Number(memory.readBigUInt64LE(at + 16));
      return memory.subarray(at + 24, at + 24 + size).toString();
    }
  }
  return null;
}

console.log(JSON.stringify({ out: record(1n), err: record(2n), end: record(3n), trap }));
