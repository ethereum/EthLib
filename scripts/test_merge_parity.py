"""Tests of `merge_parity.py` on shard counts written here."""

import contextlib
import io
import json
import re
import tempfile
import unittest
from pathlib import Path

import merge_parity as merge

ROW = "execution-spec-tests - Osaka state_test"
CATALOGUE = {ROW: {"rank": 17, "cases": 5, "runnable": 4, "plan": "later"}}
SINGLE_CASE = {ROW: {"rank": 17, "cases": 1, "runnable": 1, "plan": ""}}


def shard(passed: int, failed: int = 0, catalogue: dict | None = None) -> dict:
    """The counts of one shard."""
    return {
        "catalogue": catalogue or CATALOGUE,
        "outcomes": {ROW: {"passed": passed, "failed": failed}},
    }


class Merge(unittest.TestCase):
    def run_merge(self, *shards: dict) -> tuple[int, str]:
        """The exit code and the merged report of the shards."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            paths = []
            for index, counts in enumerate(shards):
                path = root / f"{index}.json"
                path.write_text(json.dumps(counts), encoding="utf-8")
                paths.append(str(path))
            output = root / "parity.md"
            code = merge.main([str(output), *paths])
            return code, output.read_text(encoding="utf-8") if output.exists() else ""

    def test_shards_that_run_each_case_once_merge(self):
        first = shard(2)
        first["outcomes"][ROW]["disagreed"] = 1
        code, text = self.run_merge(first, shard(0, failed=1))
        self.assertEqual(code, 0)
        self.assertIn("| - | Osaka | state_test | 5 | 2 | 1 | 1 | 1 | 40.0 % | later |", text)
        self.assertIn("In all, 2 of 5 cases pass (40.0 %).", text)
        self.assertIn("1 disagree for a listed reason, and 1 fail.", text)

    def test_a_misspelled_outcome_is_rejected(self):
        counts = shard(1, catalogue=SINGLE_CASE)
        counts["outcomes"][ROW] = {"passedd": 1}
        message = f"expected passed, disagreed or failed in {ROW!r}, got 'passedd'"
        with self.assertRaisesRegex(ValueError, f"^{re.escape(message)}$"):
            self.run_merge(counts)

    def test_a_negative_outcome_count_is_rejected(self):
        message = f"expected a nonnegative failed count in {ROW!r}, got -1"
        with self.assertRaisesRegex(ValueError, f"^{re.escape(message)}$"):
            self.run_merge(shard(2, failed=-1, catalogue=SINGLE_CASE))

    def test_a_runnable_count_outside_the_catalogue_range_is_rejected(self):
        for runnable, passed in ((-1, 0), (6, 6)):
            message = f"expected 0 <= runnable <= cases, got runnable={runnable}, cases=5"
            with (
                self.subTest(runnable=runnable),
                self.assertRaisesRegex(ValueError, f"^{re.escape(message)}$"),
            ):
                catalogue = {ROW: {**CATALOGUE[ROW], "runnable": runnable}}
                self.run_merge(shard(passed, catalogue=catalogue))

    def test_a_missing_case_fails(self):
        self.assertEqual(
            merge.report.merge([shard(2), shard(1)]), [f"{ROW}: 3 outcomes for 4 runnable cases"]
        )

    def test_a_case_run_twice_fails(self):
        self.assertEqual(
            merge.report.merge([shard(3), shard(2)]), [f"{ROW}: 5 outcomes for 4 runnable cases"]
        )

    def test_shards_of_different_catalogues_fail(self):
        other = {ROW: {**CATALOGUE[ROW], "runnable": 3}}
        problems = merge.report.merge([shard(3), shard(1, catalogue=other)])
        self.assertIn("the shards hold different catalogues", problems)

    def test_an_empty_catalogue_fails_in_any_position(self):
        empty = {"catalogue": {}, "outcomes": {}}
        half = shard(2)
        for shards in ((empty, half, half), (half, empty, half), (half, half, empty)):
            with self.subTest(shards=shards), contextlib.redirect_stderr(io.StringIO()) as errors:
                code, _ = self.run_merge(*shards)
                self.assertEqual(code, 1)
                self.assertEqual(errors.getvalue(), "the shards hold different catalogues\n")

    def test_only_empty_catalogues_fail(self):
        empty = {"catalogue": {}, "outcomes": {}}
        for shards in ((empty,), (empty, empty)):
            with self.subTest(shards=shards), contextlib.redirect_stderr(io.StringIO()) as errors:
                code, _ = self.run_merge(*shards)
                self.assertEqual(code, 1)
                self.assertEqual(errors.getvalue(), "the shards hold no catalogue rows\n")

    def test_a_shard_without_outcomes_can_have_the_full_catalogue(self):
        counts = {"catalogue": CATALOGUE, "outcomes": {}}
        code, _ = self.run_merge(counts, shard(4))
        self.assertEqual(code, 0)

    def test_no_argument_prints_the_usage_and_exits_with_2(self):
        usage = io.StringIO()
        with contextlib.redirect_stderr(usage), self.assertRaises(SystemExit) as stopped:
            merge.main([])
        self.assertEqual(stopped.exception.code, 2)
        self.assertEqual(
            usage.getvalue().splitlines()[0],
            "usage: merge_parity.py [-h] report [shard ...]",
        )

    def test_no_shard_fails(self):
        self.assertEqual(self.run_merge(), (1, ""))


if __name__ == "__main__":
    unittest.main()
