"""Tests of `model.py`: the statement of a theorem, the page that shows it, and the changes."""

import unittest
from typing import Any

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
