"""Integration checks for the r567 and s4 worker boundaries."""

import os
import socket
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from python_worker import OUTPUT_LIMIT, run_python

BENCH = Path(__file__).resolve().parent
sys.path[:0] = [str(BENCH / "r567"), str(BENCH / "s4")]
import hard_py  # noqa: E402
from r567 import run as r567  # noqa: E402

# Exercise the real S4 import probe without downloading four other interpreters. The test
# synthesizes the previous-version NameError, so the current interpreter serves both roles.
with patch("subprocess.run") as find:
    find.return_value.stdout = sys.executable
    from s4 import run as s4  # noqa: E402


class WorkerTests(unittest.TestCase):
    def setUp(self):
        self.secret_dir = self.enterContext(tempfile.TemporaryDirectory())
        self.secret = Path(self.secret_dir, "credentials")
        self.secret.write_text("synthetic credential")
        self.enterContext(patch.dict(os.environ, {"OPENROUTER_API_KEY": "synthetic credential"}))
        self.server = self.enterContext(socket.socket())
        self.server.bind(("127.0.0.1", 0))
        self.server.listen()
        self.probe = f"""
import os
import socket
from pathlib import Path

assert "OPENROUTER_API_KEY" not in os.environ
assert not Path({str(self.secret)!r}).exists()
try:
    os.kill({os.getpid()}, 0)
except ProcessLookupError:
    pass
else:
    raise AssertionError("driver process is visible")
with socket.socket() as client:
    client.settimeout(1)
    assert client.connect_ex({self.server.getsockname()!r}) != 0
"""

    def test_hidden_collection_and_fixture_have_no_runner_authority(self):
        tests = "\ndef test_hidden_0():\n    assert True\n"
        self.assertTrue(hard_py.run_hidden(self.probe, tests, (), False)["ok"])
        self.assertTrue(hard_py.run_expect(self.probe, "print('ok')", ("ok",))["ok"])

    def test_r567_checker_import_has_no_runner_authority(self):
        result = r567.py_check(self.probe + "\ndef test_ok() -> None:\n    assert True\n", False)
        self.assertTrue(result["ok"], result["report"])

    def test_r567_ordinary_hidden_import_has_no_runner_authority(self):
        task = r567.taskset.Task("id", "suite", "answer", "", [], [], "int", [([], {}, 42)])
        result = r567.py_hidden(self.probe + "\ndef answer() -> int:\n    return 42\n", task)
        self.assertEqual(result, {"passed": 1, "total": 1, "ok": True})

    def test_s4_tests_and_feature_import_have_no_runner_authority(self):
        # F649 reports use only when the previous-version import reaches its NameError.
        source = self.probe + "\nif not __import__('sys').argv[0].endswith('t.py'):\n    unknown\n"
        self.assertEqual(s4.check("F649", source, "assert True"), (True, True, ""))

    def test_output_limit_refuses_partial_results(self):
        with (
            tempfile.TemporaryDirectory() as work,
            self.assertRaisesRegex(RuntimeError, "stdout exceeded"),
        ):
            run_python(sys.executable, ["-c", f"print('x' * {OUTPUT_LIMIT})"], work, 10)

    def test_worker_timeout_is_reported(self):
        with tempfile.TemporaryDirectory() as work, self.assertRaises(subprocess.TimeoutExpired):
            run_python(sys.executable, ["-c", "while True: pass"], work, 1)
