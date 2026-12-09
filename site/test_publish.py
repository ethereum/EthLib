"""Tests of `publish.py` on small sites in a temporary directory."""

import hashlib
import json
import tempfile
import unittest
from pathlib import Path

import publish


def build(root: Path, sha: str, date: str, pages: dict[str, str]) -> Path:
    """A build of the site with one page per path, and the digest of each."""
    root.mkdir(parents=True)
    for path, text in pages.items():
        (root / path).mkdir(parents=True, exist_ok=True)
        (root / path / "index.html").write_text(text)
        module = "EthLib." + path.rstrip("/").replace("/", ".")
        (root / "symbols").mkdir(exist_ok=True)
        (root / "symbols" / f"{module}.json").write_text("{}")
    (root / "index.html").write_text(sha)
    digests = {p: hashlib.sha256(t.encode()).hexdigest() for p, t in pages.items()}
    (root / "pages.json").write_text(json.dumps(digests))
    (root / "build.json").write_text(json.dumps({"sha": sha, "date": date}))
    return root


class Target(unittest.TestCase):
    def test_master(self) -> None:
        t = publish.target("push", "master", "", "")
        assert t is not None
        self.assertEqual((t.version, t.path, t.base), ("master", "", None))
        self.assertEqual(t.env("/EthLib/", "https://ethereum.github.io")["SITE_BASE"], "/EthLib/")

    def test_pq_compares_with_master(self) -> None:
        t = publish.target("push", "pq", "", "")
        assert t is not None
        env = t.env("/EthLib/", "https://ethereum.github.io")
        self.assertEqual(env["SITE_BASE"], "/EthLib/branch/pq/")
        self.assertEqual(env["SITE_BASE_URL"], "https://ethereum.github.io/EthLib/")

    def test_pull_request_into_pq(self) -> None:
        t = publish.target("pull_request", "", "12", "pq")
        assert t is not None
        env = t.env("/EthLib/", "https://ethereum.github.io")
        self.assertEqual(env["SITE_BASE"], "/EthLib/pr/12/")
        self.assertEqual(env["SITE_BASE_URL"], "https://ethereum.github.io/EthLib/branch/pq/")

    def test_other_branch_has_no_site(self) -> None:
        self.assertIsNone(publish.target("push", "feature", "", ""))


class Publish(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp())
        self.pages = self.tmp / "pages"
        self.pages.mkdir()

    def put(
        self, name: str, event: str, branch: str = "", pr: str = "", base: str = "", **pages: str
    ) -> None:
        site = build(
            self.tmp / name,
            hashlib.sha1(name.encode()).hexdigest(),
            f"2026-12-0{len(name)}T12:00:00+01:00",
            {k.replace("_", "/") + "/": v for k, v in pages.items()},
        )
        target = publish.target(event, branch, pr, base)
        assert target is not None
        publish.publish(self.pages, site, target, "")

    def versions(self) -> list[str]:
        return [v.id for v in publish.read_versions(self.pages)]

    def test_master_keeps_the_other_versions(self) -> None:
        self.put("pq", "push", branch="pq", Base_A="a")
        self.put("m1", "push", branch="master", Base_A="a", Base_B="b")
        self.put("m22", "push", branch="master", Base_A="a2")
        self.assertTrue((self.pages / "branch/pq/Base/A/index.html").exists())
        self.assertFalse((self.pages / "Base/B").exists())
        self.assertEqual(self.versions(), ["master", "pq"])

    def test_preview_keeps_only_changed_pages(self) -> None:
        self.put("m", "push", branch="master", Base_A="a", Base_B="b")
        self.put("pr", "pull_request", pr="7", base="master", Base_A="a", Base_B="changed")
        preview = self.pages / "pr/7"
        self.assertFalse((preview / "Base/A").exists())
        self.assertFalse((preview / "symbols/EthLib.Base.A.json").exists())
        self.assertEqual((preview / "Base/B/index.html").read_text(), "changed")
        version = publish.read_versions(self.pages)[1]
        self.assertEqual((version.id, version.base, version.path), ("pr-7", "master", "pr/7/"))

    def test_remove_preview(self) -> None:
        self.put("m", "push", branch="master", Base_A="a")
        self.put("pr", "pull_request", pr="7", base="master", Base_A="b")
        publish.remove(self.pages, "pr-7")
        self.assertFalse((self.pages / "pr/7").exists())
        self.assertTrue((self.pages / "Base/A/index.html").exists())
        self.assertEqual(self.versions(), ["master"])

    def test_master_may_not_shadow_a_reserved_directory(self) -> None:
        site = build(self.tmp / "bad", "0" * 40, "2026-12-01T12:00:00+01:00", {"pr/": "x"})
        target = publish.target("push", "master", "", "")
        assert target is not None
        with self.assertRaises(SystemExit):
            publish.publish(self.pages, site, target, "")

    def refused(self, site: Path, target: publish.Target | None) -> str:
        """The message with which `publish` refuses a build."""
        assert target is not None
        with self.assertRaises(SystemExit) as refusal:
            publish.publish(self.pages, site, target, "")
        return str(refusal.exception)

    def test_preview_may_not_name_a_page_outside_it(self) -> None:
        self.put("m", "push", branch="master", Base_A="a")
        site = build(self.tmp / "bad", "0" * 40, "2026-12-01T12:00:00+01:00", {"Base/A/": "a"})
        (site / "pages.json").write_text(json.dumps({"../../": None}))
        self.assertEqual(
            self.refused(site, publish.target("pull_request", "", "7", "master")),
            "The digests of the preview name a page outside it.",
        )
        self.assertTrue((self.pages / "index.html").exists())
        self.assertFalse((self.pages / "pr").exists())

    def test_build_from_the_future_is_refused(self) -> None:
        site = build(self.tmp / "bad", "0" * 40, "9999-01-01T00:00:00+00:00", {"Base/A/": "a"})
        self.assertEqual(
            self.refused(site, publish.target("pull_request", "", "7", "master")),
            "The date of the build is not a past time: '9999-01-01T00:00:00+00:00'.",
        )

    def test_build_without_a_commit_is_refused(self) -> None:
        site = build(self.tmp / "bad", "main", "2026-12-01T12:00:00+01:00", {"Base/A/": "a"})
        self.assertEqual(
            self.refused(site, publish.target("push", "master", "", "")),
            "The build names no commit.",
        )

    def test_pull_request_number_is_a_number(self) -> None:
        with self.assertRaises(SystemExit) as refusal:
            publish.target("pull_request", "", "../7", "master")
        self.assertEqual(str(refusal.exception), "A pull request has a number, not '../7'.")

    def test_budget_drops_the_oldest_preview(self) -> None:
        self.put("m", "push", branch="master", Base_A="a")
        self.put("p1", "pull_request", pr="1", base="master", Base_A="x" * 400)
        self.put("p22", "pull_request", pr="2", base="master", Base_A="y" * 400)
        budget = publish.size(self.pages) - 100
        self.assertEqual(publish.keep_within_budget(self.pages, budget), ["pr-1"])
        self.assertEqual(self.versions(), ["master", "pr-2"])


if __name__ == "__main__":
    unittest.main()
