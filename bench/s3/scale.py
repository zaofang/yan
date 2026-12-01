import shutil
import statistics

import bench

root = bench.S / "runs"
root.mkdir(exist_ok=True)
for M, F in [(1, 50), (2, 50), (4, 50), (8, 50), (12, 50), (16, 50), (1, 400), (1, 800)]:
    d, _ = bench.fresh("yan", root, M, F)
    ts = {}
    for k in ("check", "test"):
        bench.sh(bench.CMDS["yan"][1][k], d)
        ts[k] = round(
            statistics.median(bench.sh(bench.CMDS["yan"][1][k], d)[0] for _ in range(3)), 3
        )
    print(M, F, ts, flush=True)
    shutil.rmtree(d)
