import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { deflateRawSync } from "node:zlib";
import { runInNewContext } from "node:vm";

// Read the codec directly from the HTML artifact shipped by tools.site_inputs.
const html = readFileSync(new URL("./index.html", import.meta.url), "utf8");
const start = html.indexOf("// A share link carries");
const end = html.indexOf('$("#share").onclick', start);
const { pack, unpack } = runInNewContext(
  html.slice(start, end) + "\n({ pack, unpack });",
  {
    atob, btoa, Blob, CompressionStream, DecompressionStream, ReadableStream, Response,
    TextDecoder, TextEncoder,
  },
);

test("share links still round trip at the UTF-8 byte limit", async () => {
  const text = "λ".repeat(128 * 1024);
  const decoded = await unpack("#" + await pack("yn", text));
  assert.equal(decoded.surface, "yn");
  assert.equal(decoded.text, text);
});

test("an oversized decompressed share link is rejected", async () => {
  const hash = "#yag/" + deflateRawSync("λ".repeat(128 * 1024) + "x").toString("base64url");
  await assert.rejects(unpack(hash), /source is too large/);
});

test("an oversized fragment is rejected before base64 decoding", async () => {
  await assert.rejects(unpack("#yir/" + "a".repeat(64 * 1024)), /too many characters/);
});
