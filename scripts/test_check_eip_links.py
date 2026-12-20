"""Tests of `check_eip_links.py` on small repositories in a temporary directory."""

import subprocess
import tempfile
import unittest
from pathlib import Path

import check_eip_links as links

PIN = "1111111111111111111111111111111111111111"
OTHER = "2222222222222222222222222222222222222222"


def sources(pin: str = PIN) -> str:
    """A `tests/sources.toml` that pins `ethereum/EIPs` at `pin`."""
    return f'[repositories."ethereum/EIPs"]\ncommit = "{pin}"\n'


def statuses(commit: str = PIN) -> str:
    """A table of statuses at `commit`: EIP-1559 is Final, EIP-7928 is in Last Call."""
    return f"# ethereum/EIPs {commit}\n1559\tFinal\n7928\tLast Call\n"


class CheckTest(unittest.TestCase):
    def repository(
        self, lean: str, baseline: str = "", table: str | None = None, pin: str = PIN
    ) -> Path:
        """A git repository with one Lean file, the pin, the table of statuses and the baseline."""
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        files = {
            "tests/sources.toml": sources(pin),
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

    def eips(self, status: str) -> tuple[Path, str]:
        """A git repository of EIPs whose one commit gives EIP-7928 `status`, and that commit."""
        eips = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (eips / "EIPS").mkdir()
        (eips / "EIPS" / "eip-7928.md").write_bytes(
            f"---\r\neip: 7928\r\nstatus: {status}\r\n---\r\n".encode()
        )
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@t"]
        subprocess.run(["git", "init", "-q"], cwd=eips, check=True)
        subprocess.run(["git", "add", "-A"], cwd=eips, check=True)
        subprocess.run([*git, "commit", "-qm", "eips"], cwd=eips, check=True)
        head = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=eips, capture_output=True, check=True, text=True
        ).stdout.strip()
        return eips, head

    def test_final_link_passes(self) -> None:
        root = self.repository("-- [eip](https://eips.ethereum.org/EIPS/eip-1559#specification)\n")
        self.assertEqual(links.check(root), [])

    def test_unlisted_link_to_last_call_fails_with_the_pinned_link(self) -> None:
        root = self.repository("-- x\n-- [eip](https://eips.ethereum.org/EIPS/eip-7928.md#a)\n")
        problems = links.check(root)
        self.assertEqual(len(problems), 1)
        self.assertIn("EthLib/Spec.lean:2: EIP-7928 is Last Call", problems[0])
        self.assertIn(f"https://github.com/ethereum/EIPs/blob/{PIN}/EIPS/eip-7928.md", problems[0])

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

    def test_link_into_the_repository_is_not_read(self) -> None:
        # The check counts website links only, so even a link at `master` passes.
        lean = "-- https://github.com/ethereum/EIPs/blob/master/EIPS/eip-7928.md#a\n"
        root = self.repository(lean)
        self.assertEqual(links.check(root), [])

    def test_link_to_an_eip_missing_from_the_table_fails(self) -> None:
        root = self.repository("-- https://eips.ethereum.org/EIPS/eip-4844\n")
        self.assertEqual(
            links.check(root),
            [
                f"EthLib/Spec.lean:1: EIP-4844 is not in {links.STATUSES}; "
                "run --refresh with a git repository of ethereum/EIPs"
            ],
        )

    def test_table_at_another_commit_fails(self) -> None:
        root = self.repository(
            "-- https://eips.ethereum.org/EIPS/eip-1559\n", table=statuses(OTHER)
        )
        self.assertIn(
            f"the statuses are at {OTHER}, but tests/sources.toml pins {PIN}", links.check(root)[0]
        )

    def test_refresh_reads_the_status_at_the_pin_not_the_working_file(self) -> None:
        eips, head = self.eips("Last Call")
        (eips / "EIPS" / "eip-7928.md").write_text("---\nstatus: Final\n---\n")
        root = self.repository("-- https://eips.ethereum.org/EIPS/eip-7928\n", pin=head)
        links.refresh(root, eips)
        self.assertEqual(
            links.read_statuses((root / links.STATUSES).read_text()), (head, {7928: "Last Call"})
        )

    def test_http_link_counts_as_a_website_link(self) -> None:
        root = self.repository("-- http://eips.ethereum.org/EIPS/eip-7928\n")
        self.assertIn("EIP-7928 is Last Call", links.check(root)[0])

    def test_refresh_refuses_a_repository_without_the_pin(self) -> None:
        eips, _ = self.eips("Final")
        root = self.repository("-- https://eips.ethereum.org/EIPS/eip-7928\n")
        with self.assertRaises(SystemExit) as raised:
            links.refresh(root, eips)
        self.assertIn(f"is not a git repository that holds {PIN}", str(raised.exception))
        self.assertEqual((root / links.STATUSES).read_text(), statuses())

    def test_refresh_refuses_a_directory_that_is_not_a_repository(self) -> None:
        eips = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (eips / "EIPS").mkdir()
        (eips / "EIPS" / "eip-7928.md").write_text("---\nstatus: Final\n---\n")
        root = self.repository("-- https://eips.ethereum.org/EIPS/eip-7928\n")
        with self.assertRaises(SystemExit):
            links.refresh(root, eips)
        self.assertEqual((root / links.STATUSES).read_text(), statuses())


if __name__ == "__main__":
    unittest.main()
