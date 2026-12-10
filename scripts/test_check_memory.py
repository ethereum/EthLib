"""Unit tests for memory measurement and classification in `scripts/check_memory.py`."""

import resource
import unittest
from types import SimpleNamespace
from unittest.mock import patch

import check_memory

GIB = check_memory.GIB
classify = check_memory.classify
WARN = 2 * GIB
FAIL = 4 * GIB


class MeasureTest(unittest.TestCase):
    """The peak memory is in bytes on every platform."""

    def test_peak_memory_is_reported_in_bytes(self) -> None:
        # The same 32 MiB peak is reported in bytes on macOS and in KiB on Linux.
        for platform, maxrss in (("darwin", 32 * 1024**2), ("linux", 32 * 1024)):
            # The fields of struct_rusage start with ru_utime, ru_stime and ru_maxrss.
            usage = resource.struct_rusage((0.0, 0.0, maxrss, *[0] * 13))
            with (
                self.subTest(platform=platform),
                # The measurement reads only the pid of the child process.
                patch("check_memory.subprocess.Popen", return_value=SimpleNamespace(pid=123)),
                patch("check_memory.os.wait4", return_value=(123, 0, usage)),
                patch("check_memory.sys.platform", platform),
            ):
                _, _, peak, _ = check_memory.measure("Example.lean")
                self.assertEqual(peak, 32 * 1024**2)


class ClassifyTest(unittest.TestCase):
    """Each limit decides the result on its own, and an exit code decides it first."""

    def test_within_every_limit(self) -> None:
        self.assertEqual(classify(GIB, 5.0, 0, WARN, FAIL, 20.0), "ok")

    def test_memory_above_the_warning(self) -> None:
        self.assertEqual(classify(3 * GIB, 5.0, 0, WARN, FAIL, 20.0), "warning")

    def test_memory_above_the_failure(self) -> None:
        self.assertEqual(classify(5 * GIB, 5.0, 0, WARN, FAIL, 20.0), "failure")

    def test_cpu_above_its_limit(self) -> None:
        self.assertEqual(classify(GIB, 21.0, 0, WARN, FAIL, 20.0), "failure")

    def test_cpu_at_its_limit(self) -> None:
        self.assertEqual(classify(GIB, 20.0, 0, WARN, FAIL, 20.0), "ok")

    def test_no_cpu_limit(self) -> None:
        self.assertEqual(classify(GIB, 1000.0, 0, WARN, FAIL), "ok")

    def test_lean_error(self) -> None:
        self.assertEqual(classify(GIB, 5.0, 1, WARN, FAIL, 20.0), "error")


if __name__ == "__main__":
    unittest.main()
