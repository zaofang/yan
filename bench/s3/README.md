# S3: dev-loop latency

`gen.py LANG DIR M F` writes the same M-module, F-function program in yan and 15 other toolchains;
`bench.py OUT.jsonl 1x20,8x50 [langs]` times check, build and test cold, warm and after a one-function
edit (env `S3_NCOLD`, `S3_N`, `S3_YAN`, `S3_TC`); `scale.py` runs yan's module-count series.
`results.jsonl`: 2026-12-01, yan 52517fd9, 4-vCPU Xeon. Study: `docs/research/2026-12-01-dev-loop.md`.
