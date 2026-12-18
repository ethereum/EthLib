"""Tests of `check_doc_names.py` on small documents and a resolver that a test supplies."""

import sys
import tempfile
import unittest
from pathlib import Path

import check_doc_names as check
from git_files import git

# A resolver that knows three declarations of EthLib, one of the toolchain, and their namespaces.
# Each namespace counts in the module of a declaration in it.
RESOLVER = """\
import sys
known = [
    ("EthLib.Base.Json.read_eq_someIff", "EthLib.Base.Proofs.Json"),
    ("EthLib.Cryptography.hashToG1_eq", "EthLib.Cryptography.Proofs.Bls.G1"),
    ("EthLib.Cryptography.hashToG2_eq", "EthLib.Cryptography.Proofs.Bls.G2"),
    ("UInt64", "Init.Prelude"),
    ("UInt64.toNat_lt_two_pow", "EthLib.Base.Proofs.Uint64"),
]
for name in filter(None, sys.stdin.read().splitlines()):
    rows = set()
    for full, module in known:
        parts = full.split(".")
        for end in range(1, len(parts) + 1):
            prefix = ".".join(parts[:end])
            kind = "declaration" if end == len(parts) else "namespace"
            if ("." + prefix).endswith("." + name):
                rows.add(name + "\\t" + module + "\\t" + kind)
    print("\\n".join(sorted(rows)), end="\\n" if rows else "")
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
        denoted = check.resolve(
            (item.name for item in found), [sys.executable, str(resolver)], Path(directory)
        )
        assert denoted is not None
        return check.problems(found, denoted)


class Reading(unittest.TestCase):
    """What the check reads in a line of Markdown."""

    def test_names_and_their_lines(self) -> None:
        found = cited("First line.\nIt cites `Json.read_eq_someIff` and `hashToG1_eq`.\n")
        self.assertEqual(
            [(item.line, item.name) for item in found],
            [(2, "Json.read_eq_someIff"), (2, "hashToG1_eq")],
        )

    def test_fenced_code_is_skipped(self) -> None:
        found = cited("```lean\n`hidden_nameA`\n```\n`shown_nameA`\n")
        self.assertEqual([item.name for item in found], ["shown_nameA"])

    def test_spans_that_are_not_names(self) -> None:
        found = cited("`2^64 - 1`, `Proofs/Json.lean`, `x >= n` and `eth_getLogs`.\n")
        self.assertEqual(found, [])

    def test_one_file_for_one_name(self) -> None:
        (item,) = cited("`hashToG1_eq` (`Proofs/Bls/G1.lean`)\n")
        self.assertEqual(item.files, ("Proofs/Bls/G1.lean",))

    def test_parallel_lists_pair_up(self) -> None:
        found = cited("`hashToG1_eq` and `hashToG2_eq` (`G1.lean` and `G2.lean`)\n")
        self.assertEqual([item.files for item in found], [("G1.lean",), ("G2.lean",)])

    def test_one_file_goes_with_the_name_before_it(self) -> None:
        found = cited("`a_eqA`, `b_eqA` and `c_eqA` (`Proofs/Bls/G1.lean`)\n")
        self.assertEqual([item.files for item in found], [(), (), ("Proofs/Bls/G1.lean",)])

    def test_files_pair_with_the_last_names(self) -> None:
        found = cited("`a_eqA`, `b_eqA` and `c_eqA` (`G1.lean` and `G2.lean`)\n")
        self.assertEqual([item.files for item in found], [(), ("G1.lean",), ("G2.lean",)])

    def test_more_files_than_names(self) -> None:
        (item,) = cited("`a_eqA` (`G1.lean` and `G2.lean`)\n")
        self.assertEqual(item.files, ("G1.lean", "G2.lean"))

    def test_only_the_list_just_before_the_files(self) -> None:
        found = cited("`a_eqA` holds, so `b_eqA` (`G1.lean`)\n")
        self.assertEqual([item.files for item in found], [(), ("G1.lean",)])

    def test_text_after_the_files_gives_no_file(self) -> None:
        (item,) = cited("`a_eqA` (`G1.lean` in the same directory)\n")
        self.assertEqual(item.files, ())

    def test_a_file_after_in(self) -> None:
        found = cited("`a_eqA` in `A.lean`, and `b_eqA` and `c_eqA` in `B.lean` and `C.lean`\n")
        self.assertEqual([item.files for item in found], [("A.lean",), ("B.lean",), ("C.lean",)])

    def test_files_in_the_parentheses_of_the_names(self) -> None:
        found = cited("(`a_eqA`, `b_eqA`, `A.lean`, `c_eqA`, `C.lean`) and (`d_eqA`, same file)\n")
        self.assertEqual(
            [item.files for item in found], [("A.lean",), ("A.lean",), ("C.lean",), ()]
        )

    def test_a_digit_before_a_capital_is_camel_case(self) -> None:
        self.assertEqual([item.name for item in cited("`bls12Pairing_ok`\n")], ["bls12Pairing_ok"])

    def test_lower_case_names_with_a_theorem_part(self) -> None:
        text = "`sum_map_le`, `foldl_congr`, `compute_cells`, `get_head` and `apply_deposit`\n"
        self.assertEqual([item.name for item in cited(text)], ["sum_map_le", "foldl_congr"])

    def test_what_the_check_reads(self) -> None:
        text = (
            "`Base.Json.read`, `read_eq_someIff`, `anchorEpoch`, `compute_cells`, `state.slot`,"
            " `_of_run`, `x` and `total` (`Message.lean`).\n"
        )
        self.assertEqual(
            [item.name for item in cited(text)], ["Base.Json.read", "read_eq_someIff", "total"]
        )


class Resolving(unittest.TestCase):
    """What the check reports."""

    def test_full_short_and_partial_names_resolve(self) -> None:
        text = "`EthLib.Base.Json.read_eq_someIff`, `read_eq_someIff` and `Json.read_eq_someIff`\n"
        self.assertEqual(resolved(text), [])

    def test_a_namespace_resolves(self) -> None:
        self.assertEqual(resolved("`Base.Json`\n"), [])

    def test_a_part_of_a_name_does_not_resolve(self) -> None:
        self.assertEqual(
            resolved("`Json.read_eq_some`\n"),
            ["DOC.md:1: `Json.read_eq_some` names no declaration or namespace"],
        )

    def test_a_missing_name_gives_its_line(self) -> None:
        self.assertEqual(
            resolved("One.\n\nIt uses `removedTheorem_eq`.\n"),
            ["DOC.md:3: `removedTheorem_eq` names no declaration or namespace"],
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
        self.assertEqual(
            resolved("`hashToG1_eq` and `hashToG2_eq` (`G1.lean` and `G2.lean`)\n"), []
        )
        self.assertEqual(
            resolved("`hashToG1_eq` and `hashToG2_eq` (`G2.lean` and `G1.lean`)\n"),
            [
                "DOC.md:1: `hashToG1_eq` is not declared in `G2.lean`",
                "DOC.md:1: `hashToG2_eq` is not declared in `G1.lean`",
            ],
        )

    def test_a_file_after_in_is_checked(self) -> None:
        text = "(`hashToG1_eq` in `Bls/G1.lean`, `hashToG2_eq` in `Bls/G2.lean`)\n"
        self.assertEqual(resolved(text), [])
        self.assertEqual(
            resolved("(`hashToG1_eq` in `Bls/G2.lean`, `hashToG2_eq` in `Bls/G1.lean`)\n"),
            [
                "DOC.md:1: `hashToG1_eq` is not declared in `Bls/G2.lean`",
                "DOC.md:1: `hashToG2_eq` is not declared in `Bls/G1.lean`",
            ],
        )

    def test_a_namespace_needs_a_file_that_declares_in_it(self) -> None:
        self.assertEqual(resolved("`Base.Json` (`Base/Proofs/Json.lean`)\n"), [])
        self.assertEqual(
            resolved("`Base.Json` (`Bogus.lean`)\n"),
            ["DOC.md:1: `Base.Json` is not declared in `Bogus.lean`"],
        )

    def test_a_name_of_the_toolchain_has_no_file_to_check(self) -> None:
        self.assertEqual(resolved("are `UInt64` (`Networking/Discv5/Message.lean`)\n"), [])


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
