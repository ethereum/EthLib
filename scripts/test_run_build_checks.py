"""Unit tests for the parallel build verification check runner."""

import sys
import unittest
from pathlib import Path

from run_build_checks import Check, build_checks, run_all


class RunBuildChecksTests(unittest.TestCase):
    def test_build_checks_respects_optional_flags(self) -> None:
        base = {c.name for c in build_checks()}
        self.assertIn("known answers", base)
        self.assertNotIn("build pipeline regressions", base)
        self.assertNotIn("downstream package", base)

        full = {c.name for c in build_checks(with_bindings=True, with_downstream=True)}
        self.assertIn("build pipeline regressions", full)
        self.assertIn("downstream package", full)

    def test_run_all_collects_passes_and_failures_with_prebuilt_env(self) -> None:
        checks = [
            Check(
                "pass-prebuilt",
                (sys.executable, "-c", "import os; assert os.environ['ETHLIB_PREBUILT'] == '1'"),
            ),
            Check(
                "custom-env",
                (sys.executable, "-c", "import os; assert os.environ['SAMPLE_FLAG'] == 'ok'"),
                env=(("SAMPLE_FLAG", "ok"),),
            ),
            Check(
                "fail-check",
                (sys.executable, "-c", "import sys; print('boom'); sys.exit(3)"),
            ),
        ]
        results = {r.check.name: r for r in run_all(checks, workers=3, root=Path.cwd())}
        self.assertEqual(results["pass-prebuilt"].returncode, 0)
        self.assertEqual(results["custom-env"].returncode, 0)
        self.assertEqual(results["fail-check"].returncode, 3)
        self.assertIn("boom", results["fail-check"].output)


if __name__ == "__main__":
    unittest.main()
