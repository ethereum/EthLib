"""Tests of `check_doc_names.py` on small documents and a resolver that a test supplies."""

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

import check_doc_names as check
from git_files import git

# A resolver that knows some declarations of EthLib, one of the toolchain, and their namespaces.
# Each namespace counts in the module of a declaration in it.
RESOLVER = """\
import sys
known = [
    ("EthLib.Base.Json.read_eq_someIff", "EthLib.Base.Proofs.Json"),
    ("EthLib.Cryptography.hashToG1_eq", "EthLib.Cryptography.Proofs.Bls.G1"),
    ("EthLib.Cryptography.hashToG2_eq", "EthLib.Cryptography.Proofs.Bls.G2"),
    ("EthLib.Cryptography.Bls.msm", "EthLib.Cryptography.Bls.G1"),
    ("EthLib.Cryptography.Bls.msm.toPoint_eq", "EthLib.Cryptography.Proofs.Bls.G1Msm"),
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
        found = cited("`bls12Pairing_valid`\n")
        self.assertEqual([item.name for item in found], ["bls12Pairing_valid"])

    def test_indented_and_nested_fences_are_skipped(self) -> None:
        self.assertEqual(cited("  ```\n`hidden_eqA`\n  ```\n"), [])
        self.assertEqual(cited("```\n~~~\n`hidden_eqA`\n```\n"), [])

    def test_a_double_backtick_span_is_skipped(self) -> None:
        self.assertEqual(cited("``a_eqA``\n"), [])

    def test_lists_joined_by_or(self) -> None:
        found = cited("`a_eqA` or `b_eqA` (`G1.lean` or `G2.lean`)\n")
        self.assertEqual([item.files for item in found], [("G1.lean",), ("G2.lean",)])

    def test_prose_before_parentheses_gives_no_file(self) -> None:
        (item,) = cited("`a_eqA` holds (`G1.lean`)\n")
        self.assertEqual(item.files, ())

    def test_in_pairs_only_the_joined_spans(self) -> None:
        found = cited("`a_eqA` holds; `b_eqA` in `B.lean` and `C.lean`\n")
        self.assertEqual([item.files for item in found], [(), ("B.lean", "C.lean")])
        (item,) = cited("`a_eqA` in `A.lean`; see `B.lean`\n")
        self.assertEqual(item.files, ("A.lean",))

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
            ["DOC.md:1: `Json.read_eq_some` names no declaration, namespace or module"],
        )

    def test_a_missing_name_gives_its_line(self) -> None:
        self.assertEqual(
            resolved("One.\n\nIt uses `removedTheorem_eq`.\n"),
            ["DOC.md:3: `removedTheorem_eq` names no declaration, namespace or module"],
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

    def test_one_of_several_files_must_declare_the_name(self) -> None:
        self.assertEqual(resolved("`hashToG1_eq` (`G2.lean` and `Bls/G1.lean`)\n"), [])
        self.assertEqual(
            resolved("`hashToG1_eq` (`G2.lean` and `Bogus.lean`)\n"),
            ["DOC.md:1: `hashToG1_eq` is not declared in `G2.lean` or `Bogus.lean`"],
        )

    def test_a_leading_dot_slash_is_dropped(self) -> None:
        self.assertEqual(resolved("`hashToG1_eq` (`./Proofs/Bls/G1.lean`)\n"), [])
        self.assertEqual(
            resolved("`hashToG1_eq` (`../Bls/G1.lean`)\n"),
            ["DOC.md:1: `hashToG1_eq` is not declared in `../Bls/G1.lean`"],
        )

    def test_a_declaration_is_in_its_own_file_not_in_one_of_its_lemmas(self) -> None:
        self.assertEqual(resolved("`msm` (`Bls/G1.lean`)\n"), [])
        self.assertEqual(
            resolved("`msm` (`Proofs/Bls/G1Msm.lean`)\n"),
            ["DOC.md:1: `msm` is not declared in `Proofs/Bls/G1Msm.lean`"],
        )

    def test_a_declaration_of_ethlib_is_checked_beside_one_of_the_toolchain(self) -> None:
        found = {check.Denoted("EthLib.A", "declaration"), check.Denoted("Init.B", "declaration")}
        self.assertEqual(check.evidence(found), {"EthLib.A"})

    def test_the_root_is_a_whole_part(self) -> None:
        found = {check.Denoted("EthLibX.A", "declaration"), check.Denoted("Init.B", "declaration")}
        self.assertIsNone(check.evidence(found))


class Running(unittest.TestCase):
    """The exit code and the output of the check on a repository."""

    def run_check(self, text: str, resolver: str) -> tuple[int, str, str]:
        """The exit code, the output and the errors of the check on one document."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in check.DOCUMENTS:
                (root / name).write_text("", encoding="utf-8")
            (root / "SOUNDNESS.md").write_text(text, encoding="utf-8")
            git(root, "init", "-q")
            (root / "resolver.py").write_text(resolver, encoding="utf-8")
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                code = check.main(
                    ["--root", directory, "--resolver", sys.executable, str(root / "resolver.py")]
                )
            return code, out.getvalue(), err.getvalue()

    def test_no_problem_exits_with_0(self) -> None:
        code, out, _ = self.run_check("`hashToG1_eq` (`Bls/G1.lean`)\n", RESOLVER)
        self.assertEqual((code, out), (0, ""))

    def test_a_problem_exits_with_1(self) -> None:
        code, out, _ = self.run_check("`missing_eqA`\n", RESOLVER)
        self.assertEqual(
            (code, out),
            (1, "SOUNDNESS.md:1: `missing_eqA` names no declaration, namespace or module\n"),
        )

    def test_a_failed_resolver_exits_with_2_and_shows_its_error(self) -> None:
        failing = "import sys\nprint('unknown module EthLib', file=sys.stderr)\nsys.exit(3)\n"
        for text in ("`hashToG1_eq`\n", "No name.\n"):
            code, out, err = self.run_check(text, failing)
            self.assertEqual((code, out), (2, ""))
            self.assertIn("exit 3\nunknown module EthLib", err)

    def test_a_line_that_is_not_a_row_exits_with_2(self) -> None:
        code, out, err = self.run_check("`hashToG1_eq`\n", "print('warning: stale olean')\n")
        self.assertEqual((code, out), (2, ""))
        self.assertIn("not a row of a name, a module and a kind: 'warning: stale olean'", err)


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
