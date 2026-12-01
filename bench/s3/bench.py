"""S3: time check, build and test, cold, warm and after a one-function edit, per language.

cold: a fresh project directory with a new nonce comment in every file
(toolchain and dependency caches warm).
warm: the same command again with no change.
incr: one function body in the middle module edited (behaviour unchanged), then the command.
"""

import json
import os
import shutil
import statistics
import subprocess
import sys
import time
import uuid
from pathlib import Path

import gen

S = Path(__file__).resolve().parent
TC = Path(os.environ.get("S3_TC", S / "tc"))  # zig, mojo (pip venv) and kotlin installs
YAN = os.environ.get("S3_YAN", "yan")  # a release yan with libyan_rt.a beside it
ZIG = f"{TC}/tcvenv/bin/python -m ziglang"
MOJO = f"{TC}/tcvenv/bin/mojo"
K = TC / "kotlin"
KOTLINC = f"{K}/kotlinc"
KSTD = f"{K}/kotlin-stdlib-2.4.21.jar"
NODE_MODULES = S / "node_modules_shared"

# lang -> (generator, {kind: command}, run command for the built program)
CMDS = {
    "yan": (
        "yan",
        {
            "check": f"{YAN} check",
            "build": f"{YAN} build src/main.yag -o app",
            "test": f"{YAN} test",
        },
        "./app",
    ),
    "rust": (
        "rust",
        {"check": "cargo check -q", "build": "cargo build -q", "test": "cargo test -q"},
        "./target/debug/bench",
    ),
    "go": (
        "go",
        {"check": "go vet ./...", "build": "go build -o app .", "test": "go test ./..."},
        "./app",
    ),
    "zig": (
        "zig",
        {
            "check": f"{ZIG} build-exe main.zig -fno-emit-bin",
            "build": f"{ZIG} build-exe main.zig",
            "test": f"{ZIG} test main.zig",
        },
        "./main 2>&1",
    ),
    "ocaml": (
        "ocaml",
        {"check": "dune build @check", "build": "dune build ./bin/main.exe", "test": "dune test"},
        "./_build/default/bin/main.exe",
    ),
    "haskell": (
        "haskell",
        {
            "check": "ghc --make -v0 -fno-code -fwrite-interface -outputdir build Main.hs",
            "build": "ghc --make -v0 -O0 -outputdir build -o app Main.hs",
            "test": "ghc --make -v0 -O0 -outputdir build -main-is Test -o test Test.hs && ./test",
        },
        "./app",
    ),
    "kotlin": (
        "kotlin",
        {
            "build": f"{KOTLINC} -nowarn src -d out",
            "test": f"{KOTLINC} -nowarn src test -d outt && java -cp outt:{KSTD} tests.TestsKt",
        },
        f"java -cp out:{KSTD} MainKt",
    ),
    "csharp": (
        "csharp",
        {"build": "dotnet build app -v q --nologo", "test": "dotnet test tests -v q --nologo"},
        "dotnet app/bin/Debug/net8.0/App.dll",
    ),
    "ts-tsc": (
        "ts",
        {"check": "tsc --noEmit", "build": "tsc", "test": "tsc && node --test dist/node_all.js"},
        "node dist/main.js",
    ),
    "ts-bun": (
        "ts",
        {"build": "bun build main.ts --outdir out --target bun", "test": "bun test"},
        "bun out/main.js",
    ),
    "python-mypy": (
        "python",
        {"check": "mypy .", "test": "python3 -m pytest -q -p no:cacheprovider"},
        None,
    ),
    "python-pyright": ("python", {"check": "pyright"}, None),
    "nim": (
        "nim",
        {
            "check": "nim check --hints:off main.nim",
            "build": "nim c --hints:off --nimcache:nimcache -o:app main.nim",
            "test": "nim c -r --hints:off --nimcache:nimcache_t -o:tests tests.nim",
        },
        "./app",
    ),
    "elixir": ("elixir", {"build": "mix compile", "test": "mix test"}, "mix run -e Main.run"),
    "mojo": (
        "mojo",
        {"build": f"{MOJO} build main.mojo -o app", "test": f"{MOJO} build tests.mojo -o t && ./t"},
        "./app",
    ),
}

ENV = dict(
    os.environ,
    GOTOOLCHAIN="go1.27.1",
    GOFLAGS="-buildvcs=false",
    DOTNET_CLI_TELEMETRY_OPTOUT="1",
    DOTNET_NOLOGO="1",
    MIX_ENV="dev",
    CARGO_TERM_COLOR="never",
    NO_COLOR="1",
)
ENV.pop("CARGO_TARGET_DIR", None)


def sh(cmd: str, cwd: Path, env=ENV) -> tuple[float, int, str]:
    t = time.perf_counter()
    p = subprocess.run(
        cmd, shell=True, cwd=cwd, env=env, capture_output=True, text=True, stdin=subprocess.DEVNULL
    )
    return time.perf_counter() - t, p.returncode, (p.stdout + p.stderr)[-2000:]


def fresh(lang: str, root: Path, M: int, F: int) -> tuple[Path, str]:
    nonce = uuid.uuid4().hex
    d = root / nonce[:8]
    gen.write(CMDS[lang][0], d, M, F, nonce, False)
    if lang == "ts-tsc":
        (d / "node_modules").symlink_to(NODE_MODULES)
    return d, nonce


def bench(lang: str, kind: str, M: int, F: int, root: Path, n_cold: int, n: int) -> dict:
    g, cmds, run = CMDS[lang]
    cmd = cmds[kind]
    res: dict = {
        "lang": lang,
        "kind": kind,
        "M": M,
        "F": F,
        "cold": [],
        "warm": [],
        "incr": [],
        "errors": [],
    }
    expect = str(gen.ref(M, F, gen.XS_MAIN, 3, M - 1))
    d, _ = fresh(lang, root, M, F)
    sh(cmd, d)  # prime toolchain-level caches
    shutil.rmtree(d, ignore_errors=True)
    d = nonce = None
    for c in range(n_cold):
        if d:
            shutil.rmtree(d, ignore_errors=True)
        if lang == "csharp":
            sh("dotnet build-server shutdown", root)
        d, nonce = fresh(lang, root, M, F)
        t, rc, out = sh(cmd, d)
        if rc:
            res["errors"].append(("cold", out))
            return res
        res["cold"].append(t)
        if c == 0 and kind == "build" and run:
            _, rc, out = sh(run, d)
            if expect not in out.split():
                res["errors"].append(("run", out))
    for _ in range(n):
        t, rc, out = sh(cmd, d)
        if rc:
            res["errors"].append(("warm", out))
            break
        res["warm"].append(t)
    edit = False
    for _ in range(n):
        edit = not edit
        changed = gen.write(g, d, M, F, nonce, edit)
        assert len(changed) == 1, changed
        t, rc, out = sh(cmd, d)
        if rc:
            res["errors"].append(("incr", out))
            break
        res["incr"].append(t)
    shutil.rmtree(d, ignore_errors=True)
    return res


def main():
    out = Path(sys.argv[1])
    sizes = [tuple(map(int, s.split("x"))) for s in sys.argv[2].split(",")]
    langs = sys.argv[3].split(",") if len(sys.argv) > 3 and sys.argv[3] else list(CMDS)
    n_cold, n = int(os.environ.get("S3_NCOLD", 3)), int(os.environ.get("S3_N", 5))
    root = S / "runs"
    root.mkdir(exist_ok=True)
    done = set()
    if out.exists():
        for line in out.read_text().splitlines():
            r = json.loads(line)
            done.add((r["lang"], r["kind"], r["M"], r["F"]))
    for M, F in sizes:
        for lang in langs:
            for kind in CMDS[lang][1]:
                if (lang, kind, M, F) in done:
                    continue
                r = bench(lang, kind, M, F, root, n_cold, n)
                med = {
                    p: round(statistics.median(r[p]), 3) if r[p] else None
                    for p in ("cold", "warm", "incr")
                }
                print(lang, kind, f"{M}x{F}", med, "ERR" if r["errors"] else "", flush=True)
                with out.open("a") as fh:
                    fh.write(json.dumps(r) + "\n")


if __name__ == "__main__":
    main()
