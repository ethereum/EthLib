"""Tests of `model.py`: the statement of a theorem, the subject it attaches to, and the changes."""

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
    name: str, kind: str, module: str, consts: tuple[str, ...] = (), conclusion: int = 0
) -> dict[str, Any]:
    """A declaration as the extractor writes it."""
    return {
        "name": name,
        "kind": kind,
        "module": module,
        "private": False,
        "doc": None,
        "axioms": [],
        "typeConsts": list(consts),
        "conclusion": conclusion,
        "parts": [],
    }


def library(*decls: dict[str, Any], characterizes: dict[str, str] | None = None) -> model.Library:
    """A library of declarations without sources; attaching needs none."""
    return model.Library({d["name"]: d for d in decls}, {}, {}, characterizes or {})


class Attach(unittest.TestCase):
    SPEC = "EthLib.Consensus.Rules"
    PROOFS = "EthLib.Consensus.Proofs.Rules"

    def test_named_definition_first(self) -> None:
        lib = library(
            decl("EthLib.f", "def", self.SPEC),
            decl("EthLib.g", "def", self.SPEC),
            decl("EthLib.g_ok", "theorem", self.PROOFS, ("EthLib.f", "EthLib.g"), 2),
        )
        self.assertEqual(lib.about["EthLib.g"], ["EthLib.g_ok"])
        self.assertEqual(lib.also["EthLib.g_ok"], ["EthLib.f"])

    def test_rarest_function_before_a_common_one(self) -> None:
        common = [decl(f"EthLib.c{i}", "theorem", self.PROOFS, ("EthLib.epoch",)) for i in range(5)]
        lib = library(
            decl("EthLib.epoch", "def", self.SPEC),
            decl("EthLib.slash", "def", self.SPEC),
            *common,
            decl("EthLib.t", "theorem", self.PROOFS, ("EthLib.epoch", "EthLib.slash"), 1),
        )
        self.assertIn("EthLib.t", lib.about["EthLib.slash"])

    def test_function_before_type_and_constant(self) -> None:
        lib = library(
            decl("EthLib.State", "structure", self.SPEC),
            decl("EthLib.LIMIT", "constant", self.SPEC),
            decl("EthLib.step", "def", self.SPEC),
            decl(
                "EthLib.t", "theorem", self.PROOFS, ("EthLib.State", "EthLib.LIMIT", "EthLib.step")
            ),
        )
        self.assertEqual(lib.about["EthLib.step"], ["EthLib.t"])
        # The types add nothing to the list of what else the theorem is about.
        self.assertEqual(lib.also["EthLib.t"], ["EthLib.LIMIT"])

    def test_own_domain_before_a_helper_of_another(self) -> None:
        lib = library(
            decl("EthLib.Base.add", "def", "EthLib.Base.Uint64"),
            decl("EthLib.Consensus.epoch", "def", self.SPEC),
            *[
                decl(f"EthLib.c{i}", "theorem", self.PROOFS, ("EthLib.Consensus.epoch",))
                for i in range(3)
            ],
            decl("EthLib.t", "theorem", self.PROOFS, ("EthLib.Base.add", "EthLib.Consensus.epoch")),
        )
        self.assertIn("EthLib.t", lib.about["EthLib.Consensus.epoch"])

    def test_claim_of_main_contract_wins(self) -> None:
        lib = library(
            decl("EthLib.f", "def", self.SPEC),
            decl("EthLib.g", "def", self.SPEC),
            decl("EthLib.g_ok", "theorem", self.PROOFS, ("EthLib.f", "EthLib.g")),
            characterizes={"EthLib.g_ok": "EthLib.f"},
        )
        self.assertEqual(lib.about["EthLib.f"], ["EthLib.g_ok"])

    def test_no_subject_goes_to_the_proof_module(self) -> None:
        lib = library(decl("EthLib.t", "theorem", self.PROOFS))
        self.assertEqual(lib.facts[self.PROOFS], ["EthLib.t"])
        self.assertEqual(lib.page_of["EthLib.t"], self.PROOFS)

    def test_private_theorem_is_left_out(self) -> None:
        hidden = decl("EthLib.t", "theorem", self.PROOFS, ("EthLib.f",))
        hidden["private"] = True
        lib = library(decl("EthLib.f", "def", self.SPEC), hidden)
        self.assertNotIn("EthLib.f", lib.about)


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
