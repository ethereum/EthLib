"""Tests of `check_eip_links.py` on small repositories in a temporary directory."""

import subprocess
import tempfile
import unittest
from pathlib import Path

import check_eip_links as links

PIN = "1111111111111111111111111111111111111111"
OTHER = "2222222222222222222222222222222222222222"

SOURCES = f"""\
[repositories."ethereum/EIPs"]
commit = "{PIN}"
"""


def statuses(commit: str = PIN) -> str:
    """A table of statuses at `commit`: EIP-1559 is Final, EIP-7928 is in Last Call."""
    return f"# ethereum/EIPs {commit}\n1559\tFinal\n7928\tLast Call\n"


class CheckTest(unittest.TestCase):
    def repository(self, lean: str, baseline: str = "", table: str | None = None) -> Path:
        """A git repository with one Lean file, the pin, the table of statuses and the baseline."""
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        files = {
            "tests/sources.toml": SOURCES,
            links.STATUSES: statuses() if table is None else table,
            links.BASELINE: "# The links that remain to pin.\n\n" + baseline,
            "EthLib/Spec.lean": lean,
        }
        for name, text in files.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(text, encoding="utf-8")
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "add", "-A"], cwd=root, check=True)
        return root

    def test_final_link_passes(self) -> None:
        root = self.repository("-- [eip](https://eips.ethereum.org/EIPS/eip-1559#specification)\n")
        self.assertEqual(links.check(root), [])

    def test_unlisted_link_to_last_call_fails_with_the_pinned_link(self) -> None:
        root = self.repository("-- x\n-- [eip](https://eips.ethereum.org/EIPS/eip-7928.md#a)\n")
        problems = links.check(root)
        self.assertEqual(len(problems), 1)
        self.assertIn("EthLib/Spec.lean:2: EIP-7928 is Last Call", problems[0])
        self.assertIn(
            f"https://gh.072103.xyz/ethereum/EIPs/blob/{PIN}/EIPS/eip-7928.md", problems[0]
        )

    def test_listed_link_passes(self) -> None:
        lean = "-- https://eips.ethereum.org/EIPS/eip-7928\n-- https://eips.ethereum.org/EIPS/eip-7928\n"
        root = self.repository(lean, "EthLib/Spec.lean EIP-7928 2\n")
        self.assertEqual(links.check(root), [])

    def test_one_more_link_than_listed_fails(self) -> None:
        lean = "-- https://eips.ethereum.org/EIPS/eip-7928\n-- https://eips.ethereum.org/EIPS/eip-7928\n"
        root = self.repository(lean, "EthLib/Spec.lean EIP-7928 1\n")
        self.assertIn("EIP-7928 is Last Call", links.check(root)[0])

    def test_stale_entry_fails(self) -> None:
        root = self.repository(
            "-- https://eips.ethereum.org/EIPS/eip-7928\n", "EthLib/Spec.lean EIP-7928 2\n"
        )
        self.assertEqual(
            links.check(root),
            [
                f"{links.BASELINE}: EthLib/Spec.lean has 1 of the 2 listed links to EIP-7928 at "
                "eips.ethereum.org; lower or remove its entry"
            ],
        )

    def test_pinned_link_is_not_counted(self) -> None:
        lean = f"-- https://gh.072103.xyz/ethereum/EIPs/blob/{PIN}/EIPS/eip-7928.md#a\n"
        root = self.repository(lean)
        self.assertEqual(links.check(root), [])

    def test_link_to_an_eip_missing_from_the_table_fails(self) -> None:
        root = self.repository("-- https://eips.ethereum.org/EIPS/eip-4844\n")
        self.assertEqual(
            links.check(root),
            [
                f"EthLib/Spec.lean:1: EIP-4844 is not in {links.STATUSES}; "
                "run --refresh with a checkout of ethereum/EIPs at the pin"
            ],
        )

    def test_table_at_another_commit_fails(self) -> None:
        root = self.repository(
            "-- https://eips.ethereum.org/EIPS/eip-1559\n", table=statuses(OTHER)
        )
        self.assertIn(
            f"the statuses are at {OTHER}, but tests/sources.toml pins {PIN}", links.check(root)[0]
        )

    def test_refresh_reads_the_status_of_each_linked_eip(self) -> None:
        root = self.repository("-- https://eips.ethereum.org/EIPS/eip-7928\n")
        checkout = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (checkout / "EIPS").mkdir()
        (checkout / "EIPS" / "eip-7928.md").write_bytes(
            b"---\r\neip: 7928\r\nstatus: Last Call\r\n---\r\n"
        )
        links.refresh(root, checkout)
        self.assertEqual(
            links.read_statuses((root / links.STATUSES).read_text()), (PIN, {7928: "Last Call"})
        )

    def test_http_link_counts_as_a_website_link(self) -> None:
        root = self.repository("-- http://eips.ethereum.org/EIPS/eip-7928\n")
        self.assertIn("EIP-7928 is Last Call", links.check(root)[0])

    def test_refresh_refuses_a_git_checkout_at_another_commit(self) -> None:
        root = self.repository("-- https://eips.ethereum.org/EIPS/eip-7928\n")
        checkout = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (checkout / "EIPS").mkdir()
        (checkout / "EIPS" / "eip-7928.md").write_text("---\nstatus: Final\n---\n")
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@t"]
        subprocess.run(["git", "init", "-q"], cwd=checkout, check=True)
        subprocess.run(["git", "add", "-A"], cwd=checkout, check=True)
        subprocess.run([*git, "commit", "-qm", "eips"], cwd=checkout, check=True)
        with self.assertRaises(SystemExit) as raised:
            links.refresh(root, checkout)
        self.assertIn(f"but tests/sources.toml pins {PIN}", str(raised.exception))
        self.assertEqual((root / links.STATUSES).read_text(), statuses())


if __name__ == "__main__":
    unittest.main()
