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


def github(ref: str, eip: int = 7928) -> str:
    """A link to the EIP document at a branch, tag or commit."""
    return f"https://github.com/ethereum/EIPs/blob/{ref}/EIPS/eip-{eip}.md"


def pin_message(
    eip: int, at: str = "EthLib/Spec.lean:1", found: int = 1, listed: int = 0, suffix: str = ""
) -> str:
    """The message of `found` links to `eip`, not Final, `listed` in the baseline, with `suffix`."""
    return (
        f"{at}: EIP-{eip} is {STATUSES[eip]} at {PIN}, so link "
        f"https://github.com/ethereum/EIPs/blob/{PIN}/EIPS/eip-{eip}.md{suffix} "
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
        self.assertEqual(links.check(root), [pin_message(7928, "EthLib/Spec.lean:2", suffix="#a")])

    def test_website_replacement_keeps_the_suffix_of_the_first_link(self) -> None:
        for ending, suffix in (
            ("#specification", "#specification"),
            ("/#gas-cost.", "#gas-cost"),
            ("#gas-cost-/", "#gas-cost"),
            ("#gas-cost.-/", "#gas-cost"),
            ("#modified-compute_fork_digest", "#modified-compute_fork_digest"),
            ("?plain=1#L49", "?plain=1#L49"),
            ("/#.", ""),
            ("?", ""),
        ):
            with self.subTest(ending=ending):
                root = self.repository(
                    f"-- {website(7928)}{ending} {website(7928)}#another\n",
                    "EthLib/Spec.lean EIP-7928 1\n",
                )
                self.assertEqual(
                    links.check(root), [pin_message(7928, found=2, listed=1, suffix=suffix)]
                )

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

    def test_repository_link_needs_the_full_pin(self) -> None:
        for ref in ("master", "release/v1", "v1.0", PIN[:8], OTHER):
            with self.subTest(ref=ref):
                root = self.repository(f"-- x\n-- [section]({github(ref)}#specification)\n")
                message = (
                    f"EthLib/Spec.lean:2: EIP-7928 is Last Call at {PIN}, so replace "
                    f"the link at {ref} with {github(PIN)}#specification\n"
                )
                self.assertEqual(self.run_main(root), (1, "", message))

    def test_pinned_link_and_historical_final_link_pass(self) -> None:
        root = self.repository(f"-- {github(PIN)}#specification {github(OTHER, 1559)}\n")
        self.assertEqual(links.check(root), [])

    def test_other_github_document_urls_also_need_the_pin(self) -> None:
        for prefix in (
            "http://github.com/ethereum/eips/tree",
            "https://github.com/ethereum/EIPs/raw",
            "https://www.github.com/ethereum/EIPs/blame",
            "https://raw.githubusercontent.com/ethereum/EIPs",
        ):
            with self.subTest(prefix=prefix):
                root = self.repository(f"-- {prefix}/master/EIPS/eip-7928.md?plain=1#L49-L51\n")
                self.assertEqual(
                    links.check(root),
                    [
                        f"EthLib/Spec.lean:1: EIP-7928 is Last Call at {PIN}, so replace "
                        f"the link at master with {github(PIN)}?plain=1#L49-L51"
                    ],
                )

    def test_trailing_slash_and_comment_end_do_not_hide_a_link(self) -> None:
        root = self.repository(
            f"/- {github('master')}-/\n"
            f"-- [text]({github('master')}/#specification)\n"
            f"/- {github('master')}#L49-/\n"
            f"-- See {github('master')}#specification.\n"
            f"-- _{github('master')}_\n"
            f"-- Is it {github('master')}?\n"
            f"/- {github('master')}#-/\n"
        )
        suffixes = ("", "#specification", "#L49", "#specification", "", "", "")
        self.assertEqual(
            links.check(root),
            [
                f"EthLib/Spec.lean:{line}: EIP-7928 is Last Call at {PIN}, so replace "
                f"the link at master with {github(PIN)}{suffix}"
                for line, suffix in enumerate(suffixes, start=1)
            ],
        )

    def test_only_website_links_count_towards_the_baseline(self) -> None:
        root = self.repository(
            f"-- {website(7928)} [a]({github(PIN)}) [b]({github(OTHER)}) <{github('main')}#L49>\n",
            "EthLib/Spec.lean EIP-7928 1\n",
        )
        self.assertEqual(
            links.check(root),
            [
                f"EthLib/Spec.lean:1: EIP-7928 is Last Call at {PIN}, so replace "
                f"the link at {ref} with {github(PIN)}{fragment}"
                for ref, fragment in ((OTHER, ""), ("main", "#L49"))
            ],
        )

    def test_repository_link_needs_a_status_even_at_the_pin(self) -> None:
        root = self.repository(f"-- {github(PIN, 4844)}\n")
        self.assertEqual(
            links.check(root),
            [
                f"EthLib/Spec.lean:1: EIP-4844 is not in {links.STATUSES}; "
                "run --refresh with a git repository of ethereum/EIPs"
            ],
        )

    def test_assets_and_other_repositories_are_not_eip_documents(self) -> None:
        root = self.repository(
            "-- https://github.com/ethereum/EIPs/blob/master/assets/eip-8253/alloc.json\n"
            "-- https://github.com/other/EIPs/blob/master/EIPS/eip-7928.md\n"
            "-- https://github.com/ethereum/ERCs/blob/master/ERCS/erc-20.md\n"
            f"-- {github('master')}.json\n"
            f"-- {github('master')}/other.md\n"
        )
        self.assertEqual(links.check(root), [])

    def test_a_pin_cannot_make_a_moved_erc_stub_a_source(self) -> None:
        root = self.repository(f"-- {github(PIN, 20)}\n", table=statuses() + "20\tMoved\n")
        self.assertEqual(
            links.check(root),
            [
                "EthLib/Spec.lean:1: EIP-20 moved out of ethereum/EIPs; "
                "link it in its new repository"
            ],
        )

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

    def test_refresh_includes_repository_links_and_checks_the_new_pin(self) -> None:
        eips, old = self.eips("Draft")
        _, new = self.eips("Last Call", eips)
        root = self.repository(f"-- {website(1559)} {github(old)}\n", pin=old)
        links.refresh(root, eips)
        self.assertEqual(
            links.read_statuses((root / links.STATUSES).read_text()),
            (old, {1559: "Final", 7928: "Draft"}, []),
        )
        self.assertEqual(links.check(root), [])
        (root / links.SOURCES).write_text(sources(new))
        self.assertIn(
            f"the statuses are at {old}, but tests/sources.toml pins {new}", links.check(root)[0]
        )
        links.refresh(root, eips)
        self.assertEqual(
            links.check(root),
            [
                f"EthLib/Spec.lean:1: EIP-7928 is Last Call at {new}, so replace "
                f"the link at {old} with {github(new)}"
            ],
        )
        (root / "EthLib/Spec.lean").write_text(f"-- {website(1559)} {github(new)}\n")
        self.assertEqual(links.check(root), [])

    def test_refresh_refuses_a_moved_erc(self) -> None:
        eips, head = self.eips("Final")
        for url in (website(20), github(head, 20)):
            with self.subTest(url=url):
                root = self.repository(f"-- {url}\n", pin=head)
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
