"""Tests of `check_doc_names.py` on small documents and a resolver that a test supplies."""

import sys
import tempfile
import unittest
from pathlib import Path

import check_doc_names as check
from git_files import git

# A resolver that knows three declarations and one namespace.
RESOLVER = """\
import sys
known = {
    "EthLib.Base.Json.read_eq_some_iff": "EthLib.Base.Proofs.Json",
    "EthLib.Cryptography.hashToG1_eq": "EthLib.Cryptography.Proofs.Bls.G1",
    "EthLib.Cryptography.hashToG2_eq": "EthLib.Cryptography.Proofs.Bls.G2",
    "EthLib.Base.Json": "",
}
for name in filter(None, sys.stdin.read().splitlines()):
    for full, module in known.items():
        if ("." + full).endswith("." + name):
            print(name + "\\t" + module)
"""


def cited(text: str) -> list[check.Cited]:
    """The names that the check reads in a text."""
    return check.cited_in("DOC.md", text)


def resolved(text: str) -> list[str]:
    """The problems of a text, against the declarations of `RESOLVER`."""
    with tempfile.TemporaryDirectory() as directory:
        resolver = Path(directory) / "resolver.py"
        resolver.write_text(RESOLVER, encoding="utf-8")
        found = cited(text)
        modules = check.resolve(
            (item.name for item in found), [sys.executable, str(resolver)], Path(directory)
        )
        return check.problems(found, modules)


class Reading(unittest.TestCase):
    """What the check reads in a line of Markdown."""

    def test_names_and_their_lines(self) -> None:
        found = cited("First line.\nIt cites `Json.read_eq_some_iff` and `hashToG1_eq`.\n")
        self.assertEqual(
            [(item.line, item.name) for item in found],
            [(2, "Json.read_eq_some_iff"), (2, "hashToG1_eq")],
        )

    def test_fenced_code_is_skipped(self) -> None:
        found = cited("```lean\n`hidden`\n```\n`shown`\n")
        self.assertEqual([item.name for item in found], ["shown"])

    def test_spans_that_are_not_names(self) -> None:
        found = cited("`2^64 - 1`, `Proofs/Json.lean`, `x >= n` and `eth_getLogs`.\n")
        self.assertEqual(found, [])

    def test_one_file_for_one_name(self) -> None:
        (item,) = cited("`hashToG1_eq` (`Proofs/Bls/G1.lean`)\n")
        self.assertEqual(item.files, ("Proofs/Bls/G1.lean",))

    def test_parallel_lists_pair_up(self) -> None:
        found = cited("`hashToG1_eq` and `hashToG2_eq` (`G1.lean` and `G2.lean`)\n")
        self.assertEqual([item.files for item in found], [("G1.lean",), ("G2.lean",)])

    def test_one_file_for_a_list(self) -> None:
        found = cited("`a_eq`, `b_eq` and `c_eq` (`Proofs/Bls/G1.lean`)\n")
        self.assertEqual([item.files for item in found], [("Proofs/Bls/G1.lean",)] * 3)

    def test_a_list_of_other_length_allows_each_file(self) -> None:
        found = cited("`a_eq`, `b_eq` and `c_eq` (`G1.lean` and `G2.lean`)\n")
        self.assertEqual([item.files for item in found], [("G1.lean", "G2.lean")] * 3)

    def test_only_the_list_just_before_the_files(self) -> None:
        found = cited("`a_eq` holds, so `b_eq` (`G1.lean`)\n")
        self.assertEqual([item.files for item in found], [(), ("G1.lean",)])


class Resolving(unittest.TestCase):
    """What the check reports."""

    def test_full_short_and_partial_names_resolve(self) -> None:
        text = "`EthLib.Base.Json.read_eq_some_iff`, `read_eq_some_iff` and `Json.read_eq_some_iff`\n"
        self.assertEqual(resolved(text), [])

    def test_a_namespace_resolves(self) -> None:
        self.assertEqual(resolved("`Base.Json`\n"), [])

    def test_a_part_of_a_name_does_not_resolve(self) -> None:
        self.assertEqual(
            resolved("`son.read_eq_some_iff`\n"),
            ["DOC.md:1: `son.read_eq_some_iff` names no declaration or namespace"],
        )

    def test_a_missing_name_gives_its_line(self) -> None:
        self.assertEqual(
            resolved("One.\n\nIt uses `removed_theorem`.\n"),
            ["DOC.md:3: `removed_theorem` names no declaration or namespace"],
        )

    def test_the_right_file_passes(self) -> None:
        self.assertEqual(resolved("`hashToG1_eq` (`Proofs/Bls/G1.lean`)\n"), [])

    def test_a_moved_name_fails_on_its_file(self) -> None:
        self.assertEqual(
            resolved("`hashToG1_eq` (`Proofs/Bls/G2.lean`)\n"),
            ["DOC.md:1: `hashToG1_eq` is not declared in `Proofs/Bls/G2.lean`"],
        )

    def test_a_file_must_match_whole_parts(self) -> None:
        self.assertEqual(
            resolved("`hashToG1_eq` (`s/G1.lean`)\n"),
            ["DOC.md:1: `hashToG1_eq` is not declared in `s/G1.lean`"],
        )

    def test_parallel_lists_check_each_pair(self) -> None:
        self.assertEqual(resolved("`hashToG1_eq` and `hashToG2_eq` (`G1.lean` and `G2.lean`)\n"), [])
        self.assertEqual(
            resolved("`hashToG1_eq` and `hashToG2_eq` (`G2.lean` and `G1.lean`)\n"),
            [
                "DOC.md:1: `hashToG1_eq` is not declared in `G2.lean`",
                "DOC.md:1: `hashToG2_eq` is not declared in `G1.lean`",
            ],
        )


class Documents(unittest.TestCase):
    """The documents that the check reads."""

    def test_top_documents_and_module_readmes(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in (
                "README.md",
                "CONTRIBUTING.md",
                "EthLib/Cryptography/Bls/README.md",
                "tests/README.md",
            ):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text("text\n", encoding="utf-8")
            git(root, "init", "-q")
            self.assertEqual(
                check.documents(root),
                [*check.DOCUMENTS, "EthLib/Cryptography/Bls/README.md"],
            )


if __name__ == "__main__":
    unittest.main()
