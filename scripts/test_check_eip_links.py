"""Tests of `check_eip_links.py` on small repositories in a temporary directory."""

import contextlib
import io
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import check_eip_links as links

PIN = "1111111111111111111111111111111111111111"
OTHER = "2222222222222222222222222222222222222222"
# The status of each EIP in the table of the tests, one EIP for each status that they need.
STATUSES = {1559: "Final", 6666: "Withdrawn", 7002: "Last Call", 7777: "Living", 7928: "Last Call"}


def sources(pin: str = PIN) -> str:
    """A `tests/sources.toml` that pins `ethereum/EIPs` at `pin`."""
    return f'[repositories."ethereum/EIPs"]\ncommit = "{pin}"\n'


def statuses(commit: str = PIN) -> str:
    """A table of the statuses of the tests at `commit`."""
    rows = "".join(f"{eip}\t{status}\n" for eip, status in STATUSES.items())
    return f"# ethereum/EIPs {commit}\n{rows}"


def website(eip: int) -> str:
    """The link to the page of `eip` on the website."""
    return f"https://eips.ethereum.org/EIPS/eip-{eip}"


def pin_message(eip: int, at: str = "EthLib/Spec.lean:1", found: int = 1, listed: int = 0) -> str:
    """The message of `found` links to `eip`, not Final, where the baseline lists `listed`."""
    return (
        f"{at}: EIP-{eip} is {STATUSES[eip]} at {PIN}, so link "
        f"https://github.com/ethereum/EIPs/blob/{PIN}/EIPS/eip-{eip}.md "
        "in place of eips.ethereum.org; "
        f"the file has {found} such links and {links.BASELINE} lists {listed}"
    )


class CheckTest(unittest.TestCase):
    """The problems that the check reports on a small repository, and what --refresh writes."""

    def repository(
        self,
        source: str,
        baseline: str = "",
        table: str | None = None,
        pin: str = PIN,
        others: dict[str, str] | None = None,
    ) -> Path:
        """A git repository with Lean files, the pin, the table of statuses and the baseline."""
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        files = {
            "tests/sources.toml": sources(pin),
            links.STATUSES: statuses() if table is None else table,
            links.BASELINE: "# The links that remain to pin.\n\n" + baseline,
            "EthLib/Spec.lean": source,
            **(others or {}),
        }
        for name, text in files.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(text, encoding="utf-8")
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "add", "-A"], cwd=root, check=True)
        return root

    def eips(self, status: str, eips: Path | None = None) -> tuple[Path, str]:
        """A git repository of EIPs with a new commit giving EIP-7928 `status`, and that commit."""
        if eips is None:
            eips = Path(self.enterContext(tempfile.TemporaryDirectory()))
            (eips / "EIPS").mkdir()
            subprocess.run(["git", "init", "-q"], cwd=eips, check=True)
        (eips / "EIPS" / "eip-7928.md").write_bytes(
            f"---\r\neip: 7928\r\nstatus: {status}\r\n---\r\n".encode()
        )
        (eips / "EIPS" / "eip-1559.md").write_text("---\nstatus: Final\n---\n")
        # The stub that a moved ERC leaves in `ethereum/EIPs`.
        (eips / "EIPS" / "eip-20.md").write_text("---\nstatus: Moved\n---\n")
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false"]
        subprocess.run(["git", "add", "-A"], cwd=eips, check=True)
        subprocess.run([*git, "commit", "-qm", status], cwd=eips, check=True)
        head = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=eips, capture_output=True, check=True, text=True
        ).stdout.strip()
        return eips, head

    def run_main(self, root: Path) -> tuple[int, str, str]:
        """The exit code, the standard output and the standard error of the check at `root`."""
        out, err = io.StringIO(), io.StringIO()
        with (
            mock.patch.object(links, "ROOT", root),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(err),
        ):
            code = links.main(["check_eip_links.py"])
        return code, out.getvalue(), err.getvalue()

    def test_final_link_passes(self) -> None:
        root = self.repository("-- [eip](https://eips.ethereum.org/EIPS/eip-1559#specification)\n")
        self.assertEqual(links.check(root), [])

    def test_unlisted_link_to_last_call_fails_with_the_pinned_link(self) -> None:
        root = self.repository("-- x\n-- [eip](https://eips.ethereum.org/EIPS/eip-7928.md#a)\n")
        self.assertEqual(links.check(root), [pin_message(7928, "EthLib/Spec.lean:2")])

    def test_listed_link_passes(self) -> None:
        root = self.repository(
            f"-- {website(7928)}\n-- {website(7928)}\n", "EthLib/Spec.lean EIP-7928 2\n"
        )
        self.assertEqual(links.check(root), [])

    def test_one_more_link_than_listed_fails_at_the_first_link(self) -> None:
        root = self.repository(
            f"-- {website(7928)}\n-- {website(7928)}\n", "EthLib/Spec.lean EIP-7928 1\n"
        )
        self.assertEqual(links.check(root), [pin_message(7928, found=2, listed=1)])

    def test_second_link_on_a_line_counts(self) -> None:
        root = self.repository(f"-- <{website(1559)}> and <{website(7928)}>\n")
        self.assertEqual(links.check(root), [pin_message(7928)])

    def test_withdrawn_and_living_links_fail(self) -> None:
        root = self.repository(f"-- {website(6666)} {website(7777)}\n")
        self.assertEqual(links.check(root), [pin_message(6666), pin_message(7777)])

    def test_links_count_per_file_under_the_library(self) -> None:
        link = f"-- {website(7928)}\n"
        others = {"EthLib/A/B.lean": link, "EthLib/C.lean": link, "scripts/X.lean": link}
        root = self.repository("", "EthLib/A/B.lean EIP-7928 1\n", others=others)
        # A file that git would add counts too, so the check sees a new file before `git add`.
        (root / "EthLib" / "D.lean").write_text(link)
        self.assertEqual(
            links.check(root),
            [pin_message(7928, "EthLib/C.lean:1"), pin_message(7928, "EthLib/D.lean:1")],
        )

    def test_stale_entry_fails(self) -> None:
        root = self.repository(f"-- {website(7928)}\n", "EthLib/Spec.lean EIP-7928 2\n")
        self.assertEqual(
            links.check(root),
            [
                f"{links.BASELINE}: EthLib/Spec.lean has 1 of the 2 listed links to EIP-7928 at "
                "eips.ethereum.org; lower or remove its entry"
            ],
        )

    def test_stale_entries_come_sorted(self) -> None:
        root = self.repository("", "EthLib/Spec.lean EIP-7928 1\nEthLib/Spec.lean EIP-7002 1\n")
        self.assertEqual(
            links.check(root),
            [
                f"{links.BASELINE}: EthLib/Spec.lean has 0 of the 1 listed links to EIP-{eip} at "
                "eips.ethereum.org; lower or remove its entry"
                for eip in (7002, 7928)
            ],
        )

    def test_malformed_and_second_entries_fail(self) -> None:
        baseline = (
            "EthLib/Spec.lean EIP-7928 1\nEthLib/Spec.lean 7928 1\nEthLib/Spec.lean EIP-7928 1\n"
        )
        root = self.repository(f"-- {website(7928)}\n", baseline)
        self.assertEqual(
            links.check(root),
            [
                f"{links.BASELINE}:4: expected a file, EIP-<number> and a count",
                f"{links.BASELINE}:5: a second entry for EthLib/Spec.lean EIP-7928",
            ],
        )

    def test_only_website_links_count_towards_the_baseline(self) -> None:
        # The same EIP appears at two revisions and once on the website.
        source = (
            f"-- https://github.com/ethereum/EIPs/blob/{PIN}/EIPS/eip-7928.md\n"
            f"-- {website(7928)} https://github.com/ethereum/EIPs/blob/{OTHER}/EIPS/eip-7928.md\n"
        )
        root = self.repository(source, "EthLib/Spec.lean EIP-7928 1\n")
        self.assertEqual(links.check(root), [])
        (root / links.BASELINE).write_text("")
        self.assertEqual(links.check(root), [pin_message(7928, "EthLib/Spec.lean:2")])

    def test_link_to_an_eip_missing_from_the_table_fails(self) -> None:
        # Its baseline entry is not called stale, since its links are not counted.
        root = self.repository(f"-- {website(4844)}\n", "EthLib/Spec.lean EIP-4844 1\n")
        self.assertEqual(
            links.check(root),
            [
                f"EthLib/Spec.lean:1: EIP-4844 is not in {links.STATUSES}; "
                "run --refresh with a git repository of ethereum/EIPs"
            ],
        )

    def test_table_at_another_commit_fails(self) -> None:
        root = self.repository(f"-- {website(1559)}\n", table=statuses(OTHER))
        self.assertIn(
            f"the statuses are at {OTHER}, but tests/sources.toml pins {PIN}", links.check(root)[0]
        )

    def test_table_without_its_commit_fails(self) -> None:
        root = self.repository(f"-- {website(1559)}\n", table="1559\tFinal\n")
        self.assertEqual(
            links.check(root),
            [f"{links.STATUSES}: no '# ethereum/EIPs <commit>' header; rebuild it"],
        )

    def test_http_link_counts_as_a_website_link(self) -> None:
        root = self.repository("-- http://eips.ethereum.org/EIPS/eip-7928\n")
        self.assertEqual(links.check(root), [pin_message(7928)])

    def test_main_returns_one_on_a_problem(self) -> None:
        self.assertEqual(
            self.run_main(self.repository(f"-- {website(7928)}\n")),
            (1, "", pin_message(7928) + "\n"),
        )

    def test_main_returns_zero_and_counts_the_listed_links(self) -> None:
        root = self.repository(
            f"-- {website(7928)} {website(7928)}\n", "EthLib/Spec.lean EIP-7928 2\n"
        )
        code, out, err = self.run_main(root)
        self.assertEqual((code, err), (0, ""))
        self.assertTrue(out.endswith(f"that {links.BASELINE} lists (2).\n"), out)

    def test_refresh_reads_the_status_at_the_pin_not_the_working_file(self) -> None:
        eips, head = self.eips("Last Call")
        (eips / "EIPS" / "eip-7928.md").write_text("---\nstatus: Final\n---\n")
        root = self.repository(f"-- {website(7928)}\n", pin=head)
        links.refresh(root, eips)
        self.assertEqual(
            links.read_statuses((root / links.STATUSES).read_text()),
            (head, {7928: "Last Call"}, []),
        )

    def test_refresh_reads_the_pin_not_a_later_commit(self) -> None:
        eips, pin = self.eips("Last Call")
        self.eips("Final", eips)
        root = self.repository(f"-- {website(1559)} {website(7928)}\n", pin=pin)
        links.refresh(root, eips)
        self.assertEqual(
            links.read_statuses((root / links.STATUSES).read_text()),
            (pin, {1559: "Final", 7928: "Last Call"}, []),
        )

    def test_refresh_reads_only_the_eips_linked_on_the_website(self) -> None:
        eips, pin = self.eips("Last Call")
        root = self.repository(
            f"-- {website(1559)} https://github.com/ethereum/EIPs/blob/{OTHER}/EIPS/eip-7928.md\n",
            pin=pin,
        )
        links.refresh(root, eips)
        self.assertEqual(
            links.read_statuses((root / links.STATUSES).read_text()), (pin, {1559: "Final"}, [])
        )
        self.assertEqual(links.check(root), [])

    def test_refresh_refuses_a_moved_erc(self) -> None:
        eips, head = self.eips("Final")
        root = self.repository(f"-- {website(20)}\n", pin=head)
        with self.assertRaises(SystemExit) as raised:
            links.refresh(root, eips)
        self.assertEqual(
            str(raised.exception),
            "EIP-20 moved out of ethereum/EIPs; link it in its new repository",
        )
        self.assertEqual((root / links.STATUSES).read_text(), statuses())

    def test_refresh_refuses_a_repository_without_the_pin(self) -> None:
        eips, _ = self.eips("Final")
        root = self.repository(f"-- {website(7928)}\n")
        with self.assertRaises(SystemExit) as raised:
            links.refresh(root, eips)
        self.assertIn(f"is not a git repository that holds {PIN}", str(raised.exception))
        self.assertEqual((root / links.STATUSES).read_text(), statuses())

    def test_refresh_refuses_a_directory_that_is_not_a_repository(self) -> None:
        eips = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (eips / "EIPS").mkdir()
        (eips / "EIPS" / "eip-7928.md").write_text("---\nstatus: Final\n---\n")
        root = self.repository(f"-- {website(7928)}\n")
        with self.assertRaises(SystemExit) as raised:
            links.refresh(root, eips)
        self.assertIn(f"is not a git repository that holds {PIN}", str(raised.exception))
        self.assertEqual((root / links.STATUSES).read_text(), statuses())

    def test_refresh_refuses_a_path_that_is_not_a_directory(self) -> None:
        root = self.repository(f"-- {website(7928)}\n")
        with self.assertRaises(SystemExit) as raised:
            links.refresh(root, root / "missing")
        self.assertEqual(str(raised.exception), f"{root / 'missing'} is not a directory")


if __name__ == "__main__":
    unittest.main()
