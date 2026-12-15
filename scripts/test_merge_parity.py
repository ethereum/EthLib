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
CATALOGUE = {
    ROW: {
        "rank": 17,
        "cases": 5,
        "runnable": 4,
        "plan": "later",
        "digest": merge.report.digest(list("abcd")),
    }
}
SINGLE_CASE = {
    ROW: {"rank": 17, "cases": 1, "runnable": 1, "plan": "", "digest": merge.report.digest(["a"])}
}


def shard(
    passed: int,
    failed: int = 0,
    catalogue: dict | None = None,
    *,
    index: int = 1,
    ids: str | None = None,
) -> dict:
    """The counts of one shard."""
    return {
        "catalogue": catalogue or CATALOGUE,
        "index": index,
        "count": 2,
        "identities": {ROW: list(ids if ids is not None else "abcd"[: passed + failed])},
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
        first = shard(2, ids="cab")
        first["outcomes"][ROW]["disagreed"] = 1
        code, text = self.run_merge(first, shard(0, failed=1, index=2, ids="d"))
        self.assertEqual(code, 0)
        self.assertTrue(text.startswith("# Parity with the official test suites"))
        self.assertIn("| - | Osaka | state_test | 5 | 2 | 1 | 1 | 1 | 40.0 % | later |", text)
        self.assertIn("In all, 2 of 5 cases pass (40.0 %).", text)
        self.assertIn("1 disagree for a listed reason, and 1 fail.", text)

    def test_repeated_shard_hides_a_missing_shard_from_the_counts(self):
        half = shard(2)
        with contextlib.redirect_stderr(io.StringIO()) as errors:
            code, text = self.run_merge(half, half)
        self.assertEqual(code, 1)
        self.assertTrue(text.startswith("**Parity merge check failed.**"))
        self.assertEqual(
            errors.getvalue().splitlines(),
            [
                "repeated parity shard 1/2",
                f"{ROW}: a case ran more than once",
            ],
        )

    def test_repeated_case_with_the_right_total_fails(self):
        problems = merge.report.merge([shard(2), shard(2, index=2, ids="bc")])
        self.assertEqual(problems, [f"{ROW}: a case ran more than once"])

    def test_unlisted_case_with_the_right_total_fails(self):
        problems = merge.report.merge([shard(2), shard(2, index=2, ids="ce")])
        self.assertEqual(problems, [f"{ROW}: the cases run differ from the runnable cases"])

    def test_missing_empty_shard_fails(self):
        self.assertEqual(merge.report.merge([shard(4)]), ["expected 2 shards, got 1"])

    def test_mixed_shard_counts_fail(self):
        first = {**shard(2), "count": 3}
        second = shard(2, index=2, ids="cd")
        self.assertEqual(merge.report.merge([second, first]), ["expected 3 shards, got 2"])

    def test_missing_evidence_for_one_outcome_fails(self):
        first = shard(2, ids="a")
        second = shard(2, index=2, ids="bcd")
        self.assertEqual(
            merge.report.merge([first, second]),
            [f"shard {index}/2: case and outcome counts differ for {ROW}" for index in (1, 2)],
        )

    def test_a_missing_identifier_is_not_a_repeated_case(self):
        problems = merge.report.merge([shard(2, ids="a"), shard(2, index=2, ids="cd")])
        self.assertEqual(problems, [f"shard 1/2: case and outcome counts differ for {ROW}"])

    def test_identities_of_a_row_without_outcomes_fail(self):
        second = shard(2, index=2, ids="cd")
        second["identities"]["ghost"] = ["z"]
        problems = merge.report.merge([shard(2), second])
        self.assertEqual(problems, ["shard 2/2: case and outcome counts differ for ghost"])

    def test_outcomes_of_a_row_without_identities_fail(self):
        second = shard(2, index=2, ids="cd")
        del second["identities"][ROW]
        problems = merge.report.merge([shard(2), second])
        self.assertEqual(problems, [f"shard 2/2: case and outcome counts differ for {ROW}"])

    def test_an_empty_row_outside_the_catalogue_merges(self):
        second = shard(2, index=2, ids="cd")
        second["outcomes"]["ghost"] = {}
        self.assertEqual(merge.report.merge([shard(2), second]), [])

    def test_invalid_shard_number_fails(self):
        for index in (0, 3):
            message = f"^expected a shard k/n with 1 <= k <= n, got {index}/2$"
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, message):
                merge.report.merge([shard(2, index=index), shard(2, index=2, ids="cd")])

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
            merge.report.merge([shard(2), shard(1, index=2)]),
            [f"{ROW}: 3 outcomes for 4 runnable cases"],
        )

    def test_a_case_run_twice_fails(self):
        self.assertEqual(
            merge.report.merge([shard(3), shard(2, index=2)]),
            [f"{ROW}: 5 outcomes for 4 runnable cases"],
        )

    def test_shards_of_different_catalogues_fail(self):
        other = {ROW: {**CATALOGUE[ROW], "runnable": 3}}
        problems = merge.report.merge([shard(3), shard(1, catalogue=other)])
        self.assertIn("the shards hold different catalogues", problems)

    def test_an_empty_catalogue_fails_in_any_position(self):
        empty = {**shard(0), "catalogue": {}, "outcomes": {}}
        first, last = shard(2), shard(2, ids="cd")
        for shards in ((empty, first, last), (first, empty, last), (first, last, empty)):
            with self.subTest(shards=shards), contextlib.redirect_stderr(io.StringIO()) as errors:
                code, _ = self.run_merge(
                    *[{**s, "index": i + 1, "count": len(shards)} for i, s in enumerate(shards)]
                )
                self.assertEqual(code, 1)
                self.assertEqual(errors.getvalue(), "the shards hold different catalogues\n")

    def test_only_empty_catalogues_fail(self):
        empty = {**shard(0), "catalogue": {}, "outcomes": {}}
        for shards in ((empty,), (empty, empty)):
            with self.subTest(shards=shards), contextlib.redirect_stderr(io.StringIO()) as errors:
                code, _ = self.run_merge(
                    *[{**s, "index": i + 1, "count": len(shards)} for i, s in enumerate(shards)]
                )
                self.assertEqual(code, 1)
                self.assertEqual(errors.getvalue(), "the shards hold no catalogue rows\n")

    def test_a_shard_without_outcomes_can_have_the_full_catalogue(self):
        counts = {**shard(0), "outcomes": {}}
        code, _ = self.run_merge(counts, shard(4, index=2))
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
