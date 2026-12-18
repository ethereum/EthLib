"""Tests of `check_named_fields.py` on planted rows of the tool and planted added lines."""

import contextlib
import io
import unittest
from unittest import mock

import check_named_fields as check


def site(text: str = "⟨0, 0⟩", **changes: object) -> check.Site:
    """A constructor of a two-field point in a definition, with the given changes."""
    values: dict[str, object] = {
        "path": "EthLib/A.lean",
        "line": 3,
        "column": 2,
        "context": "definition",
        "structure": "EthLib.A.Point",
        "is_class": False,
        "fields": ("x", "y"),
        "proofs": frozenset(),
        "depended": frozenset(),
        "text": text,
    }
    values.update(changes)
    return check.Site(**values)  # type: ignore[arg-type]


class Parse(unittest.TestCase):
    def test_row(self):
        row = "EthLib/A.lean\t3\t2\t4\tstatement\tEthLib.A.B\tfalse\tvalue,lt\tlt\t\t⟨1, h⟩"
        [found] = check.parse(row)
        self.assertEqual(found.line, 3)
        self.assertEqual(found.fields, ("value", "lt"))
        self.assertEqual(found.proofs, frozenset({"lt"}))
        self.assertEqual(found.depended, frozenset())
        self.assertEqual(found.text, "⟨1, h⟩")

    def test_line_separator_in_text(self):
        row = "EthLib/A.lean\t3\t2\t3\tdefinition\tEthLib.A.P\tfalse\tx,y\t\t\t⟨1,\u2028 2⟩"
        [found] = check.parse(row + "\n")
        self.assertEqual(found.text, "⟨1,\u2028 2⟩")

    def test_malformed_row_is_a_tool_failure(self):
        with self.assertRaises(RuntimeError):
            check.parse("EthLib/A.lean\t3\tdefinition")


class Exempt(unittest.TestCase):
    def test_definition_and_statement_apply(self):
        self.assertIsNone(check.exempt(site()))
        self.assertIsNone(check.exempt(site(context="statement")))
        self.assertIsNone(check.exempt(site(context="instance")))

    def test_proofs_tactics_and_patterns(self):
        for context in ("proof", "tactic", "pattern"):
            self.assertIsNotNone(check.exempt(site(context=context)))

    def test_class(self):
        self.assertIsNotNone(check.exempt(site(is_class=True)))

    def test_one_field(self):
        self.assertIsNotNone(check.exempt(site("⟨3⟩", fields=("value",))))

    def test_value_with_proof(self):
        bounded = site(fields=("value", "lt"), proofs=frozenset({"lt"}))
        self.assertIsNotNone(check.exempt(bounded))

    def test_dependent_pair(self):
        self.assertIsNotNone(check.exempt(site(fields=("fork", "state"), depended={"fork"})))

    def test_three_fields_with_a_dependent_one_apply(self):
        recent = site("⟨f, h, o⟩", fields=("fork", "header", "ommers"), depended={"fork"})
        self.assertIsNone(check.exempt(recent))

    def test_numbered_fields(self):
        lanes = site("⟨a, b, c, d⟩", fields=("a0", "a1", "a2", "a3"))
        self.assertIsNotNone(check.exempt(lanes))
        self.assertIsNotNone(check.exempt(site(fields=("w0", "w1", "w2", "w3", "top"))))

    def test_few_numbered_fields_apply(self):
        self.assertIsNone(check.exempt(site(fields=("c0", "c1"))))

    def test_eta_form(self):
        self.assertIsNotNone(check.exempt(site("⟨p.x, p.y⟩")))
        self.assertIsNotNone(check.exempt(site("⟨s.header.x, s.header.y⟩")))

    def test_projections_of_an_expression_apply(self):
        self.assertIsNone(check.exempt(site("⟨-a.x, -a.y⟩")))
        self.assertIsNone(check.exempt(site("⟨f a.x, f a.y⟩")))
        self.assertIsNone(check.exempt(site("⟨p.y, p.x⟩")))


class Findings(unittest.TestCase):
    def test_only_added_lines(self):
        sites = [site(line=3), site(line=9)]
        self.assertEqual([s.line for s in check.findings(sites, {"EthLib/A.lean": {9}})], [9])

    def test_every_line_without_a_base(self):
        self.assertEqual(len(check.findings([site(line=3), site(line=9)], None)), 2)

    def test_removed_constructor_is_old(self):
        moved = site("⟨a,\n   b⟩")
        self.assertEqual(check.findings([moved], None, "x := ⟨a, b⟩ y"), [])
        self.assertEqual(check.findings([moved], None, "⟨a, c⟩"), [moved])

    def test_exempt_file(self):
        [path] = check.EXEMPT_FILES
        self.assertEqual(check.findings([site(path=path)], None), [])

    def test_a_place_counts_once(self):
        self.assertEqual(len(check.findings([site(), site()], None)), 1)


class Main(unittest.TestCase):
    def run_main(self, argv: list[str], sites: list[check.Site]) -> tuple[int, str]:
        out = io.StringIO()
        with (
            mock.patch.object(check, "run_tool", return_value=sites),
            mock.patch.object(check, "TOOL", mock.Mock(is_file=lambda: True)),
            contextlib.redirect_stdout(out),
        ):
            code = check.main(["check_named_fields.py", *argv])
        return code, out.getvalue()

    def test_finding_fails(self):
        code, out = self.run_main(["EthLib/A.lean"], [site()])
        self.assertEqual(code, 1)
        self.assertIn("EthLib/A.lean:3: `⟨…⟩` builds `Point`", out)
        self.assertIn("{ x := …, y := … }", out)

    def test_github_annotation(self):
        _, out = self.run_main(["--github", "EthLib/A.lean"], [site()])
        self.assertTrue(out.startswith("::error file=EthLib/A.lean,line=3,title=Named fields::"))

    def test_exempt_passes(self):
        code, out = self.run_main(["EthLib/A.lean"], [site(context="proof")])
        self.assertEqual(code, 0)
        self.assertIn("No anonymous constructor.", out)

    def test_base_reads_only_files_with_an_added_bracket(self):
        added = {"EthLib/A.lean": {3}, "EthLib/B.lean": {1}}
        with (
            mock.patch.object(check, "added_lines", return_value=added),
            mock.patch.object(check, "untracked_lines", return_value={}),
            mock.patch.object(check, "removed_text", return_value=""),
            mock.patch.object(check, "with_constructor", side_effect=lambda path, _: "A" in path),
            mock.patch.object(check, "run_tool", return_value=[site()]) as tool,
            mock.patch.object(check, "TOOL", mock.Mock(is_file=lambda: True)),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            code = check.main(["check_named_fields.py", "--base", "origin/master"])
        self.assertEqual(code, 1)
        self.assertEqual([c.args[0] for c in tool.call_args_list], ["EthLib/A.lean"])


if __name__ == "__main__":
    unittest.main()
