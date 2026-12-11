"""Execute benchmark Python in a Linux Bubblewrap sandbox (no Python dependencies)."""

import functools
import json
import os
import selectors
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

WORK = "/work"
ENV = {
    "HOME": "/tmp",
    "TMPDIR": "/tmp",
    "LC_ALL": "C.UTF-8",
    "PYTHONNOUSERSITE": "1",
    "PYTEST_DISABLE_PLUGIN_AUTOLOAD": "1",
}
OUTPUT_LIMIT = 128 * 1024  # per stream
TMP_LIMIT = str(64 * 1024 * 1024)
# Run from the empty working directory, without site initialization, before touching task files.
BOOTSTRAP = """
import os, shutil, sys
shutil.copytree("/input", ".", symlinks=True, dirs_exist_ok=True)
os.execv(sys.executable, [sys.executable, *sys.argv[1:]])
"""
RUNTIME_PATHS = """
import json, sys, sysconfig
from pathlib import Path
paths = [sys.executable]
# Before 3.14, -S leaves sys.prefix pointing at the base interpreter in a venv.
exe = Path(sys.executable)
for root in (exe.parent, exe.parent.parent):
    cfg = root / "pyvenv.cfg"
    if cfg.is_file():
        paths.append(str(cfg))
        venv = sysconfig.get_paths(scheme="venv", vars={"base": str(root), "platbase": str(root)})
        paths.extend(venv[key] for key in ("purelib", "platlib"))
        break
paths += [sysconfig.get_path(key) for key in ("stdlib", "purelib", "platlib")]
for key in ("LDLIBRARY", "INSTSONAME"):
    if name := sysconfig.get_config_var(key):
        paths.append(str(Path(sysconfig.get_config_var("LIBDIR")) / name))
if arch := sysconfig.get_config_var("MULTIARCH"):
    paths.append("/usr/lib/" + arch)
print(json.dumps(paths))
"""


@functools.cache
def runtime_paths(python: str) -> tuple[Path, ...]:
    """Inspect only the selected, trusted CPython installation, outside the task directory."""
    probe = subprocess.run(
        [python, "-I", "-S", "-c", RUNTIME_PATHS],
        cwd="/", env=ENV, capture_output=True, text=True, timeout=30, check=True,
    )  # fmt: skip
    paths = set(map(Path, json.loads(probe.stdout)))
    paths.add(Path(python).resolve())
    paths.update(map(Path, ("/lib", "/lib64", "/usr/lib64")))
    # Avoid mounting an entire home, venv, repository, or the whole of /usr. On merged-usr
    # systems /lib and /lib64 are recreated as symlinks, not expanded to directory mounts.
    return tuple(sorted((p for p in paths if p.exists()), key=lambda p: (len(p.parts), p)))


class OutputOverflow(RuntimeError):
    """The attempt failed; neither stream can be used as a checker result."""


def collect(process: subprocess.Popen, timeout: float) -> tuple[int, str, str]:
    deadline = time.monotonic() + timeout
    output = [bytearray(), bytearray()]
    with selectors.DefaultSelector() as selector:
        selector.register(process.stdout, selectors.EVENT_READ, 0)
        selector.register(process.stderr, selectors.EVENT_READ, 1)
        while selector.get_map():
            remaining = deadline - time.monotonic()
            if remaining <= 0 or not (ready := selector.select(remaining)):
                raise subprocess.TimeoutExpired(process.args, timeout)
            for key, _ in ready:
                data = output[key.data]
                chunk = os.read(key.fd, min(8192, OUTPUT_LIMIT + 1 - len(data)))
                if not chunk:
                    selector.unregister(key.fd)
                elif len(data) + len(chunk) > OUTPUT_LIMIT:
                    stream = ("stdout", "stderr")[key.data]
                    raise OutputOverflow(f"Python worker {stream} exceeded {OUTPUT_LIMIT} bytes")
                else:
                    data.extend(chunk)
    code = process.wait(timeout=max(0, deadline - time.monotonic()))
    return code, output[0].decode(errors="replace"), output[1].decode(errors="replace")


def run_python(
    python: str,
    args: list[str],
    cwd: str | Path,
    timeout: float,
    *,
    settings: dict[str, str] | None = None,
) -> subprocess.CompletedProcess:
    """Run with private mounts, PID/IPC/network namespaces and bounded diagnostics.

    The sandbox sees only trusted runtime paths and the staged inputs. Setup errors and
    output overflow abort the run instead of letting partial worker output affect scoring.
    """
    bwrap = shutil.which("bwrap", path=os.defpath)
    if bwrap is None:
        raise RuntimeError("Python benchmark isolation requires Bubblewrap (bwrap) on Linux")
    python = os.path.abspath(python)
    cmd = [
        bwrap, "--unshare-all", "--unshare-user", "--disable-userns", "--cap-drop", "ALL",
        "--new-session", "--die-with-parent", "--dev", "/dev",
        "--size", TMP_LIMIT, "--tmpfs", "/dev/shm",
        "--size", TMP_LIMIT, "--tmpfs", "/tmp", "--size", TMP_LIMIT, "--tmpfs", WORK,
    ]  # fmt: skip
    mounted = set()
    real_python = str(Path(python).resolve())
    for path in runtime_paths(python):
        if any(parent in mounted for parent in path.parents):
            continue
        if str(path) == python and python != real_python:
            # CPython locates its stdlib relative to the real executable, including uv aliases.
            # Keep the entry point too, so virtual environments still find their pyvenv.cfg.
            cmd += ["--symlink", real_python, python]
        elif path in (Path("/lib"), Path("/lib64")) and path.is_symlink():
            cmd += ["--symlink", os.readlink(path), str(path)]
        else:
            cmd += ["--ro-bind", str(path.resolve()), str(path)]
            if path.is_dir():
                mounted.add(path)
    cmd += ["--ro-bind", str(Path(cwd).resolve()), "/input", "--chdir", WORK]
    # Only the size-limited tmpfs mounts stay writable: the sandbox root and /dev are unbounded.
    cmd += ["--remount-ro", "/dev", "--remount-ro", "/"]
    env = ENV | (settings or {})
    with tempfile.TemporaryFile() as status:
        fd = status.fileno()
        cmd += ["--json-status-fd", str(fd), "--", python, "-I", "-S", "-c", BOOTSTRAP, *args]
        with subprocess.Popen(
            cmd, env=env, cwd="/", stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, pass_fds=(fd,),
        ) as process:  # fmt: skip
            try:
                code, stdout, stderr = collect(process, timeout)
            finally:
                # Killing Bubblewrap tears down the PID namespace, including worker children.
                if process.poll() is None:
                    process.kill()
        status.seek(0)
        if not any("exit-code" in json.loads(line) for line in status):
            raise RuntimeError(f"Python worker sandbox failed: {stderr.strip()[:1500]}")
    return subprocess.CompletedProcess([python, *args], code, stdout, stderr)
