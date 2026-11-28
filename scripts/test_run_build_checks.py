"""Unit tests for the parallel build verification check runner."""

import io
import sys
import unittest
from contextlib import redirect_stdout
from unittest import mock

import run_build_checks
from run_build_checks import Check, build_checks, run_all


def python_check(name: str, code: str) -> Check:
    """Return a check that runs `code` in this interpreter."""
    return Check(name, (sys.executable, "-c", code))


class RunBuildChecksTests(unittest.TestCase):
    def test_build_checks_respects_optional_flags(self) -> None:
        base = {check.name for check in build_checks()}
        self.assertIn("known answers", base)
        self.assertNotIn("build pipeline regressions", base)

        full = {check.name for check in build_checks(with_bindings=True)}
        self.assertEqual(full - base, {"build pipeline regressions"})

    def test_build_checks_lists_every_check(self) -> None:
        names = [check.name for check in build_checks(with_bindings=True)]
        expected = [
            "theorem check fixtures",
            "module system regression",
            "rule history fixtures",
            "export proof regression",
            "proof coverage fixtures",
            "accessor check fixtures",
            "declaration check fixtures",
            "known answers",
            "proof coverage",
            "defaulting accessors",
            "specification theorems",
            "rule history",
            "build pipeline regressions",
            "timing report fixtures",
            "theorem baseline fixtures",
            "runtime object selection regressions",
            "proof shard check",
            "proof shard regressions",
        ]
        self.assertEqual(names, expected)

    def test_run_all_collects_passes_and_failures_with_prebuilt_env(self) -> None:
        checks = [
            python_check("prebuilt", "import os; assert os.environ['ETHLIB_PREBUILT'] == '1'"),
            python_check("fail", "import sys; print('boom'); sys.exit(3)"),
            python_check("stderr", "import sys; sys.stderr.write('to stderr'); sys.exit(1)"),
        ]
        with redirect_stdout(io.StringIO()):
            results = {result.check.name: result for result in run_all(checks, workers=3)}
        self.assertEqual(results["prebuilt"].returncode, 0)
        self.assertEqual(results["fail"].returncode, 3)
        self.assertIn("boom", results["fail"].output)
        self.assertIn("to stderr", results["stderr"].output)

    def run_main(self, checks: list[Check]) -> tuple[int, str]:
        """Run `main` on `checks` and return its exit code and its output."""
        out = io.StringIO()
        with (
            mock.patch.object(run_build_checks, "build_checks", return_value=checks),
            redirect_stdout(out),
        ):
            code = run_build_checks.main(["--workers", "4"])
        return code, out.getvalue()

    def test_main_passes_when_every_check_passes(self) -> None:
        code, out = self.run_main([python_check("ok", "pass")])
        self.assertEqual(code, 0)
        self.assertIn("1 passed, 0 failed.", out)

    def test_main_fails_and_reports_every_kind_of_failure(self) -> None:
        checks = [
            python_check("ok", "pass"),
            python_check("exit", "print('exit detail'); raise SystemExit(3)"),
            python_check("killed", "import os, signal; os.kill(os.getpid(), signal.SIGKILL)"),
            Check("missing", ("/nonexistent/ethlib-check",)),
        ]
        code, out = self.run_main(checks)
        self.assertEqual(code, 1)
        self.assertIn("FAIL (exit 3)", out)
        self.assertIn("FAIL (exit -9)", out)
        self.assertIn("FAIL (exit 127)", out)
        self.assertIn("::group::exit\nexit detail\n::endgroup::", out)
        self.assertIn("::group::missing\n", out)
        self.assertIn("1 passed, 3 failed.", out)


if __name__ == "__main__":
    unittest.main()
