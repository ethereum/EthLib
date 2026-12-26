"""Tests of `model.py`: the statement of a theorem, the page that shows it, and the changes."""

import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Any
from unittest.mock import patch

import model


def statement(source: str) -> str:
    """The statement that `statement_end` cuts from a whole declaration."""
    return source[: model.statement_end(source, 0, len(source))].rstrip()


def definition(source: str) -> str:
    """The definition that `definition_end` keeps of a whole declaration."""
    return source[: model.definition_end(source, 0, len(source))].rstrip()


class StatementEnd(unittest.TestCase):
    def test_proof_term(self) -> None:
        self.assertEqual(statement("theorem t : a = a :=\n  rfl"), "theorem t : a = a")

    def test_tactic_proof(self) -> None:
        self.assertEqual(
            statement("theorem t (h : p) :\n    p ∧ p := by\n  exact ⟨h, h⟩"),
            "theorem t (h : p) :\n    p ∧ p",
        )

    def test_brackets_hide_a_definition(self) -> None:
        source = "theorem t (f : Nat → Nat := fun x => x) : f 0 = 0 := rfl"
        self.assertEqual(statement(source), "theorem t (f : Nat → Nat := fun x => x) : f 0 = 0")

    def test_let_owns_its_assignment(self) -> None:
        source = "theorem t : let x := 1\n    x = 1 := rfl"
        self.assertEqual(statement(source), "theorem t : let x := 1\n    x = 1")

    def test_bind_owns_no_assignment(self) -> None:
        source = "theorem t : f = do\n      let x ← g\n      return x := by\n  rfl"
        self.assertEqual(statement(source), "theorem t : f = do\n      let x ← g\n      return x")

    def test_match_alternatives_stay(self) -> None:
        source = "theorem t : f x = match x with\n    | 0 => 1\n    | _ => 2 := by\n  rfl"
        self.assertEqual(statement(source), source.removesuffix(" := by\n  rfl"))

    def test_fun_alternatives_stay(self) -> None:
        source = "theorem t : g = fun\n    | 0 => 1\n    | _ => 2 := rfl"
        self.assertEqual(statement(source), source.removesuffix(" := rfl"))

    def test_character_literals(self) -> None:
        source = "theorem t : s.head? ≠ some '[' ∧ c ≠ '\"' ∧ d ≠ '\\'' := by\n  simp"
        self.assertEqual(statement(source), source.removesuffix(" := by\n  simp"))

    def test_primes_of_names(self) -> None:
        source = "theorem t : f x' = (l[0]'(by simp)) := rfl"
        self.assertEqual(statement(source), "theorem t : f x' = (l[0]'(by simp))")

    def test_definition_keeps_its_body(self) -> None:
        source = "def f (n : Nat) : Nat :=\n  n + 1"
        self.assertEqual(definition(source), source)

    def test_termination_proofs_go(self) -> None:
        source = (
            "def f : Nat → Nat\n  | 0 => 0\n  | n + 1 => f n\n"
            "termination_by n => n\ndecreasing_by\n  simp_wf\n  omega"
        )
        self.assertEqual(definition(source), "def f : Nat → Nat\n  | 0 => 0\n  | n + 1 => f n")

    def test_termination_proof_before_a_where_stays(self) -> None:
        source = "def f (n : Nat) : Nat := go n\ntermination_by n\nwhere\n  go (k : Nat) : Nat := k"
        self.assertEqual(definition(source), source)

    def test_tactic_instance_shows_its_type(self) -> None:
        source = "instance : Decidable (Valid x) := by\n  unfold Valid\n  infer_instance"
        self.assertEqual(definition(source), "instance : Decidable (Valid x)")

    def test_equations(self) -> None:
        source = "theorem t : ∀ n : Nat, n + 0 = n\n  | 0 => rfl\n  | n + 1 => rfl"
        self.assertEqual(statement(source), "theorem t : ∀ n : Nat, n + 0 = n")

    def test_alternative_inside_a_statement_line(self) -> None:
        # A `|` within a line, as in an absolute value, is part of the statement.
        source = "theorem t : |x| = x := rfl"
        self.assertEqual(statement(source), "theorem t : |x| = x")

    def test_comments_and_strings(self) -> None:
        source = 'theorem t : f ":=" = 1 -- not := here\n    /- nor := -/ := rfl'
        self.assertEqual(
            statement(source), 'theorem t : f ":=" = 1 -- not := here\n    /- nor := -/'
        )


class SkipDoc(unittest.TestCase):
    def test_nested_comment(self) -> None:
        source = "/-- A doc /- nested -/ comment. -/\ntheorem t : True := trivial"
        self.assertEqual(source[model.skip_doc(source, 0) :], "theorem t : True := trivial")

    def test_no_doc(self) -> None:
        self.assertEqual(model.skip_doc("  def x := 1", 0), 2)


class Source(unittest.TestCase):
    TEXT = "def f (x : Nat) : Nat := x"

    def source(self, ilean: dict[str, Any]) -> model.Source:
        """The module `M` with the text above and the given `.ilean` record."""
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "M.lean").write_text(self.TEXT)
            (root / "M.ilean").write_text(json.dumps(ilean))
            with patch.object(model, "ROOT", root), patch.object(model, "ILEAN", root):
                return model.Source("M")

    def test_ilean_references_in_a_definition(self) -> None:
        # A use without a parent declaration, or over two lines, gives no link.
        nat_uses = [[0, 11, 0, 14, "f"], [0, 18, 0, 21, "f"], [0, 11, 0, 14], [0, 11, 1, 3, "f"]]
        ilean = {
            "version": 6,
            "module": "M",
            "decls": {"f": [0, 0, 0, len(self.TEXT), 0, 4, 0, 5]},
            "references": [
                [0, "Init.Prelude", "Nat"],
                {"definition": None, "usages": nat_uses},
                [1, "M", "_uniq.1"],
                {"definition": [0, 7, 0, 8], "usages": [[0, 25, 0, 26, "f"]]},
            ],
        }
        snippet = self.source(ilean).snippet("f", statement_only=False)
        self.assertEqual(snippet["refs"], [[11, 14, "Nat"], [18, 21, "Nat"], [25, 26, None]])

    def test_ilean_of_another_version_or_module_fails(self) -> None:
        for version, module in [(5, "M"), (6, "N")]:
            ilean = {"version": version, "module": module, "decls": {}, "references": []}
            with self.subTest(version=version, module=module):
                message = f"is version {version} of {module}, not version 6 of M"
                with self.assertRaisesRegex(SystemExit, message):
                    self.source(ilean)


def decl(
    name: str,
    kind: str,
    module: str,
    consts: tuple[str, ...] = (),
    conclusion: int = 0,
    *,
    private: bool = False,
) -> dict[str, Any]:
    """A declaration as the extractor writes it."""
    return {
        "name": name,
        "kind": kind,
        "module": module,
        "private": private,
        "doc": None,
        "axioms": [],
        "typeConsts": list(consts),
        "conclusion": conclusion,
    }


def span(text: str, word: str, const: str) -> list[Any]:
    """A reference to a constant at the first place where a word is in a text."""
    start = text.index(word)
    return [start, start + len(word), const]


def library(*decls: dict[str, Any], characterizes: dict[str, str] | None = None) -> model.Library:
    """A library of declarations whose modules have no source; placing them needs none."""
    names = {d["module"] for d in decls}
    return model.Library({d["name"]: d for d in decls}, {}, names, characterizes or {})


class Placement(unittest.TestCase):
    SPEC = "EthLib.Consensus.Rules"
    PROOFS = "EthLib.Consensus.Proofs.Rules"

    def test_mirrored_proofs_show_on_the_specification_page(self) -> None:
        lib = library(
            decl("EthLib.f", "def", self.SPEC),
            decl("EthLib.f_ok", "theorem", self.PROOFS),
        )
        self.assertEqual(lib.page_of, {"EthLib.f": self.SPEC, "EthLib.f_ok": self.SPEC})
        self.assertEqual(lib.proofs_of, {self.SPEC: [self.PROOFS]})

    def test_proofs_without_a_specification_keep_their_page(self) -> None:
        lib = library(
            decl("EthLib.f", "def", self.SPEC),
            decl("EthLib.t", "theorem", "EthLib.Consensus.Proofs.Rules.Lemmas"),
        )
        self.assertEqual(lib.page_of["EthLib.t"], "EthLib.Consensus.Proofs.Rules.Lemmas")
        self.assertEqual(lib.proofs_of, {})

    def test_a_theorem_about_a_definition_of_another_file_stays_in_its_file(self) -> None:
        lib = library(
            decl("EthLib.Base.Address.toU256", "def", "EthLib.Base.Address"),
            decl("EthLib.coinbase_rule", "theorem", "EthLib.Execution.Proofs.Evm.Environment"),
        )
        self.assertEqual(
            lib.page_of["EthLib.coinbase_rule"], "EthLib.Execution.Proofs.Evm.Environment"
        )

    def test_private_and_tooling_kinds_are_left_out(self) -> None:
        lib = library(
            decl("EthLib.t", "theorem", self.PROOFS, private=True),
            decl("EthLib.f", "def", self.SPEC, private=True),
            decl("EthLib.x", "field", self.SPEC),
        )
        self.assertEqual(lib.page_of, {})


class Under(unittest.TestCase):
    SPEC = "EthLib.Base.Address"
    PROOFS = "EthLib.Base.Proofs.Address"

    def definitions(self) -> list[dict[str, Any]]:
        """The definitions of the page: a type, a constant and two functions."""
        return [
            decl("EthLib.Base.Address", "type", self.SPEC),
            decl("EthLib.Base.SIZE", "constant", self.SPEC),
            decl("EthLib.Base.Address.toU256", "def", self.SPEC),
            decl("EthLib.Base.toAddressMasked", "def", self.SPEC),
        ]

    def test_named_definition_first(self) -> None:
        lib = library(
            *self.definitions(),
            decl(
                "EthLib.Base.toAddressMasked_toU256",
                "theorem",
                self.PROOFS,
                ("EthLib.Base.toAddressMasked", "EthLib.Base.Address.toU256"),
                1,
            ),
        )
        self.assertEqual(
            lib.under["EthLib.Base.toAddressMasked_toU256"], "EthLib.Base.toAddressMasked"
        )

    def test_function_before_type_and_constant(self) -> None:
        lib = library(
            *self.definitions(),
            decl(
                "EthLib.Base.Address.toNat_lt",
                "theorem",
                self.PROOFS,
                ("EthLib.Base.SIZE", "EthLib.Base.Address", "EthLib.Base.Address.toU256"),
                2,
            ),
        )
        self.assertEqual(lib.under["EthLib.Base.Address.toNat_lt"], "EthLib.Base.Address.toU256")

    def test_conclusion_before_hypotheses(self) -> None:
        lib = library(
            *self.definitions(),
            decl(
                "EthLib.Base.t",
                "theorem",
                self.PROOFS,
                ("EthLib.Base.toAddressMasked", "EthLib.Base.Address.toU256"),
                1,
            ),
        )
        self.assertEqual(lib.under["EthLib.Base.t"], "EthLib.Base.toAddressMasked")

    def test_most_specific_function(self) -> None:
        common = [
            decl(f"EthLib.Base.c{i}", "theorem", self.PROOFS, ("EthLib.Base.Address.toU256",))
            for i in range(3)
        ]
        lib = library(
            *self.definitions(),
            *common,
            decl(
                "EthLib.Base.t",
                "theorem",
                self.PROOFS,
                ("EthLib.Base.Address.toU256", "EthLib.Base.toAddressMasked"),
            ),
        )
        self.assertEqual(lib.under["EthLib.Base.t"], "EthLib.Base.toAddressMasked")

    def test_main_contract_wins(self) -> None:
        lib = library(
            *self.definitions(),
            decl(
                "EthLib.Base.toAddressMasked_spec",
                "theorem",
                self.PROOFS,
                ("EthLib.Base.toAddressMasked",),
            ),
            characterizes={"EthLib.Base.toAddressMasked_spec": "EthLib.Base.Address.toU256"},
        )
        self.assertEqual(
            lib.under["EthLib.Base.toAddressMasked_spec"], "EthLib.Base.Address.toU256"
        )

    def test_definition_of_another_page_is_no_subject(self) -> None:
        lib = library(
            *self.definitions(),
            decl(
                "EthLib.Execution.coinbase_rule",
                "theorem",
                "EthLib.Execution.Proofs.Environment",
                ("EthLib.Base.Address.toU256",),
                1,
            ),
        )
        self.assertNotIn("EthLib.Execution.coinbase_rule", lib.under)
        self.assertEqual(
            lib.page_of["EthLib.Execution.coinbase_rule"], "EthLib.Execution.Proofs.Environment"
        )

    def test_theorem_about_no_definition_stays_in_its_section(self) -> None:
        lib = library(*self.definitions(), decl("EthLib.Base.t", "theorem", self.PROOFS))
        self.assertNotIn("EthLib.Base.t", lib.under)
        self.assertEqual(lib.page_of["EthLib.Base.t"], self.SPEC)


class Laws(unittest.TestCase):
    SPEC = "EthLib.Execution.Blocks.Header"
    PROOFS = "EthLib.Execution.Proofs.Blocks.Header"
    LAWFUL = "EthLib.Execution.Blocks.instLawfulCodecHeader"

    def laws(self) -> dict[str, Any]:
        """The laws of a lawful codec of headers, as the extractor writes them."""
        statement = (
            "ofItem_toItem : ∀ (x : Header fork), Header.ofItem (Header.toItem x) = Except.ok x"
        )
        return {
            "class": "EthLib.Serialization.Rlp.LawfulCodec",
            "doc": "A codec whose two directions undo each other.",
            "covers": [
                "EthLib.Execution.Blocks.Header",
                "EthLib.Execution.Blocks.instCodecHeader",
                "EthLib.Execution.Blocks.Header.toItem",
                "EthLib.Execution.Blocks.Header.ofItem",
                "EthLib.Execution.Blocks.Header.toItem_eq",
                "EthLib.Base.Fork",
            ],
            "laws": [
                {
                    "doc": "Reading the item of a value gives the value.",
                    "statement": statement,
                    "refs": [
                        span(statement, "Header", "EthLib.Execution.Blocks.Header"),
                        span(statement, "Header.ofItem", "EthLib.Execution.Blocks.Header.ofItem"),
                        span(statement, "Header.toItem", "EthLib.Execution.Blocks.Header.toItem"),
                        span(statement, "Except.ok", "Except.ok"),
                    ],
                }
            ],
        }

    def library(self) -> model.Library:
        """A header with its codec, and the instance that proves the codec lawful."""
        lawful = decl(
            self.LAWFUL,
            "theorem",
            self.PROOFS,
            (
                "EthLib.Serialization.Rlp.LawfulCodec",
                "EthLib.Execution.Blocks.Header",
                "EthLib.Execution.Blocks.instCodecHeader",
            ),
            3,
        )
        return library(
            decl("EthLib.Execution.Blocks.Header", "structure", self.SPEC),
            decl("EthLib.Execution.Blocks.Header.toItem", "def", self.SPEC),
            decl("EthLib.Execution.Blocks.Header.ofItem", "def", self.SPEC),
            decl("EthLib.Execution.Blocks.instCodecHeader", "instance", self.SPEC),
            decl("EthLib.Execution.Blocks.Header.toItem_eq", "theorem", self.PROOFS),
            lawful | {"laws": self.laws()},
        )

    def test_instance_shows_under_the_functions_of_its_data_instance(self) -> None:
        lib = self.library()
        for name in ("Header.toItem", "Header.ofItem", "instCodecHeader"):
            self.assertEqual(lib.laws_of[f"EthLib.Execution.Blocks.{name}"], [self.LAWFUL])

    def test_definition_that_shows_the_instance_already_does_not_list_it(self) -> None:
        lib = self.library()
        self.assertEqual(lib.under[self.LAWFUL], "EthLib.Execution.Blocks.Header")
        self.assertNotIn("EthLib.Execution.Blocks.Header", lib.laws_of)

    def test_covered_constant_without_a_card_lists_nothing(self) -> None:
        lib = self.library()
        self.assertNotIn("EthLib.Base.Fork", lib.laws_of)
        self.assertNotIn("EthLib.Execution.Blocks.Header.toItem_eq", lib.laws_of)

    def test_law_text_comments_each_law_and_keeps_its_references(self) -> None:
        text, refs = model.law_text(self.laws()["laws"])
        self.assertEqual(
            text,
            "-- Reading the item of a value gives the value.\n"
            "ofItem_toItem : ∀ (x : Header fork), Header.ofItem (Header.toItem x) = Except.ok x",
        )
        self.assertEqual(
            [(text[start:end], const) for start, end, const in refs],
            [
                ("Header", "EthLib.Execution.Blocks.Header"),
                ("Header.ofItem", "EthLib.Execution.Blocks.Header.ofItem"),
                ("Header.toItem", "EthLib.Execution.Blocks.Header.toItem"),
                ("Except.ok", "Except.ok"),
            ],
        )

    def test_law_text_shifts_the_references_of_each_law(self) -> None:
        first = "a :\n  ∀ (x : T), f x = x"
        second = "b : g = f"
        text, refs = model.law_text(
            [
                {"doc": None, "statement": first, "refs": [span(first, "f", "M.f")]},
                {
                    "doc": "One line.\nAnother line.",
                    "statement": second,
                    "refs": [span(second, "g", "M.g"), span(second, "f", "M.f")],
                },
            ]
        )
        self.assertEqual(text, f"{first}\n-- One line.\n-- Another line.\n{second}")
        self.assertEqual(
            [(text[start:end], const) for start, end, const in refs],
            [("f", "M.f"), ("g", "M.g"), ("f", "M.f")],
        )
        self.assertEqual(refs[-1][0], text.rindex("f"))


class Changes(unittest.TestCase):
    def test_word_diff(self) -> None:
        self.assertEqual(
            model.word_diff("a ≤ b", "a < b"),
            [["=", "a "], ["-", "≤"], ["+", "<"], ["=", " b"]],
        )

    def test_layout_is_no_change(self) -> None:
        base = {"git": {}, "statements": {"t": {"k": "theorem", "m": "M", "s": "theorem t :\n  p"}}}
        head = {"t": {"k": "theorem", "m": "M", "s": "theorem t : p"}}
        self.assertEqual(model.changes(base, head)["changed"], [])

    def test_added_changed_removed(self) -> None:
        base = {
            "git": {},
            "statements": {
                "a": {"k": "def", "m": "M", "s": "1"},
                "b": {"k": "def", "m": "M", "s": "2"},
            },
        }
        head = {"a": {"k": "def", "m": "M", "s": "3"}, "c": {"k": "def", "m": "M", "s": "4"}}
        diff = model.changes(base, head)
        self.assertEqual([c["name"] for c in diff["added"]], ["c"])
        self.assertEqual([c["name"] for c in diff["removed"]], ["b"])
        self.assertEqual([c["name"] for c in diff["changed"]], ["a"])


class Fingerprints(unittest.TestCase):
    def test_child_summary_counts(self) -> None:
        nav = [{"module": "EthLib.A.B", "theorems": 1}]
        before = model.fingerprints({"EthLib.A": "x"}, nav)
        after = model.fingerprints({"EthLib.A": "x"}, [{"module": "EthLib.A.B", "theorems": 2}])
        self.assertIn("A/", before)
        self.assertNotEqual(before["A/"], after["A/"])

    def test_unrelated_module_does_not_count(self) -> None:
        a = model.fingerprints({"EthLib.A": "x"}, [{"module": "EthLib.AB", "theorems": 1}])
        b = model.fingerprints({"EthLib.A": "x"}, [{"module": "EthLib.AB", "theorems": 2}])
        self.assertEqual(a, b)


if __name__ == "__main__":
    unittest.main()
