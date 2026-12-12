"""Tests of `check_fork_cap.py` on small repositories in a temporary directory."""

import tempfile
import unittest
from pathlib import Path

import check_fork_cap as cap

HERE = Path(__file__).resolve().parent


CAPPED = """\
/-- The fork, capped. -/
@[export eth_a]
def aExport (fork bytes : ByteArray) : Result UInt8 := do
  let fork ← forkUpTo .glamsterdam fork
  pure 1
"""

THROUGH_HELPER = """\
/-- A helper that caps the fork. -/
def decodeAt (last : Fork) (fork bytes : ByteArray) : Result Fork := do
  forkUpTo last fork

@[export eth_b]
def bExport (fork bytes : ByteArray) : Result UInt8 := do
  let _ ← decodeAt .bpo5 fork bytes
  pure 1
"""

QUALIFIED = """\
def A.helper (fork : ByteArray) : Result ByteArray := do
  let _ ← forkUpTo .glamsterdam fork
  pure fork

namespace X
namespace A
def helper (fork : ByteArray) : Result ByteArray := pure fork
end A

def B.helper (fork : ByteArray) : Result ByteArray := _root_.A.helper fork

@[export eth_x]
def xExport (fork : ByteArray) : Result ByteArray := {name} fork
end X
"""

UNCAPPED = """\
@[export eth_c]
def cExport (fork topic : ByteArray) : Result ByteArray := do
  return messageId (← forkOfName fork) topic
"""

NO_READER = """\
-- `forkOfName` in a comment is not a call.
@[export eth_d]
def dExport (fork : ByteArray) : Result ByteArray := do
  return fork
"""


class CheckForkCap(unittest.TestCase):
    def run_check(self, files: dict[str, str], allowlist: str = "") -> list[str]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                path = root / "EthLib" / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            (root / "scripts").mkdir()
            (root / cap.ALLOWLIST).write_text(allowlist, encoding="utf-8")
            return cap.check(root)

    def test_capped_export_passes(self):
        self.assertEqual(self.run_check({"X/Exports/A.lean": CAPPED}), [])

    def test_cap_through_a_helper_passes(self):
        self.assertEqual(self.run_check({"X/Exports/B.lean": THROUGH_HELPER}), [])

    def test_qualified_helper_keeps_its_namespace(self):
        path = "X/Exports/X.lean"
        problem = f"EthLib/{path}: export xExport takes a fork but never caps it with forkUpTo"
        # Inside X, A.helper names X.A.helper even if a capped A.helper exists at the root.
        for name, expected in (
            ("A.helper", [problem]),
            ("X.A.helper", [problem]),
            ("_root_.X.A.helper", [problem]),
            ("_root_.A.helper", []),
            ("B.helper", []),
            ("X.B.helper", []),
        ):
            with self.subTest(name=name):
                source = QUALIFIED.format(name=name)
                self.assertEqual(self.run_check({path: source}), expected)

    def test_namespace_inside_a_dotted_declaration(self):
        path = "X/Exports/X.lean"
        problem = f"EthLib/{path}: export xExport takes a fork but never caps it with forkUpTo"
        source = """\
def A.helper (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
namespace X
def A.helper (_fork : ByteArray) : Result EthLib.Base.Fork := pure .glamsterdam
def B.A.helper (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
@[export eth_x]
def {name} (fork : ByteArray) : Result EthLib.Base.Fork := A.helper fork
end X
"""
        for name, expected in (("B.xExport", []), ("_root_.Y.xExport", [problem])):
            with self.subTest(name=name):
                self.assertEqual(self.run_check({path: source.format(name=name)}), expected)

    def test_later_helper_cannot_shadow_an_earlier_call(self):
        source = """\
def A.helper (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
namespace X
@[export eth_x]
def xExport (fork : ByteArray) : Result EthLib.Base.Fork := A.helper fork
def A.helper (_fork : ByteArray) : Result EthLib.Base.Fork := pure .glamsterdam
end X
"""
        self.assertEqual(self.run_check({"X/Exports/X.lean": source}), [])

    def test_field_notation_on_an_argument(self):
        source = """\
def ByteArray.checkProbe (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
@[export eth_x]
def xExport (fork : ByteArray) : Result EthLib.Base.Fork := fork.checkProbe
"""
        self.assertEqual(self.run_check({"X/Exports/X.lean": source}), [])

    def test_field_notation_on_a_local_value(self):
        source = """\
def ByteArray.checkProbe (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
@[export eth_x]
def xExport (fork : ByteArray) : Result EthLib.Base.Fork := do
  let bytes := fork
  bytes.checkProbe
"""
        self.assertEqual(self.run_check({"X/Exports/X.lean": source}), [])

    def test_dotted_end_closes_every_component(self):
        path = "X/Exports/X.lean"
        problem = f"EthLib/{path}: export xExport takes a fork but never caps it with forkUpTo"
        # After the end, A.helper names the root helper and not Outer.A.helper.
        source = """\
def A.helper (_fork : ByteArray) : Result EthLib.Base.Fork := pure .glamsterdam
def Outer.A.helper (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
namespace Outer.Inner
end Outer.Inner
@[export eth_x]
def xExport (fork : ByteArray) : Result EthLib.Base.Fork := A.helper fork
"""
        self.assertEqual(self.run_check({path: source}), [problem])

    def test_named_section_adds_no_namespace(self):
        path = "X/Exports/X.lean"
        problem = f"EthLib/{path}: export xExport takes a fork but never caps it with forkUpTo"
        # Inside section S, helper names the root helper and not S.helper.
        source = """\
def helper (_fork : ByteArray) : Result EthLib.Base.Fork := pure .glamsterdam
def S.helper (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
section S
@[export eth_x]
def xExport (fork : ByteArray) : Result EthLib.Base.Fork := helper fork
end S
"""
        self.assertEqual(self.run_check({path: source}), [problem])

    def test_scope_resolution(self):
        path = "X/Exports/X.lean"
        problem = f"EthLib/{path}: export xExport takes a fork but never caps it with forkUpTo"
        cases = {
            # Inside X, helper names the root helper and not the protected X.helper.
            "protected": (
                """\
def helper (_fork : ByteArray) : Result EthLib.Base.Fork := pure .glamsterdam
namespace X
protected def helper (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
@[export eth_x]
def xExport (fork : ByteArray) : Result EthLib.Base.Fork := helper fork
end X
""",
                [problem],
            ),
            # A public section opens a scope, so its end leaves the export inside X.
            "public section": (
                """\
def helper (_fork : ByteArray) : Result EthLib.Base.Fork := pure .glamsterdam
def X.helper (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
namespace X
@[expose] public section
end
@[export eth_x]
def xExport (fork : ByteArray) : Result EthLib.Base.Fork := helper fork
end X
""",
                [],
            ),
            # After a mutual block ends, a later X.A.helper is out of reach again.
            "after mutual": (
                """\
def A.helper (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
mutual
def m1 (n : Nat) : Nat := n
def m2 (n : Nat) : Nat := n
end
namespace X
@[export eth_x]
def xExport (fork : ByteArray) : Result EthLib.Base.Fork := A.helper fork
def A.helper (_fork : ByteArray) : Result EthLib.Base.Fork := pure .glamsterdam
end X
""",
                [],
            ),
            # The suffix match keeps every written component.
            "suffix": (
                """\
def Z.helper (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
def Outer.Inner.helper (_fork : ByteArray) : Result EthLib.Base.Fork := pure .glamsterdam
open Outer
@[export eth_x]
def xExport (fork : ByteArray) : Result EthLib.Base.Fork := Inner.helper fork
""",
                [problem],
            ),
            # A root declaration inside X has the name that a root call writes.
            "root declaration": (
                """\
namespace X
def _root_.Y.helper (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
@[export eth_x]
def xExport (fork : ByteArray) : Result EthLib.Base.Fork := _root_.Y.helper fork
end X
""",
                [],
            ),
            # A field on an argument ignores a namespace with the argument's name.
            "argument over namespace": (
                """\
def fork.check (_fork : ByteArray) : Result EthLib.Base.Fork := pure .glamsterdam
def ByteArray.check (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
@[export eth_x]
def xExport (fork : ByteArray) : Result EthLib.Base.Fork := fork.check
""",
                [],
            ),
            # The argument fork hides a definition named Foo.fork.
            "argument hides a definition": (
                """\
def Foo.fork (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
@[export eth_x]
def xExport (fork : ByteArray) : Result ByteArray := pure fork
""",
                [problem],
            ),
            # UInt8.ofNat comes from outside the scanned files, so Foo.ofNat is not a helper.
            "namespace outside the files": (
                """\
def Foo.ofNat (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
@[export eth_x]
def xExport (fork : ByteArray) : Result UInt8 := pure (UInt8.ofNat fork.size)
""",
                [problem],
            ),
        }
        for name, (source, expected) in cases.items():
            with self.subTest(name=name):
                self.assertEqual(self.run_check({path: source}), expected)

    def test_mutual_helpers_can_call_later_definitions(self):
        source = """\
mutual
def A.decode (fork : ByteArray) : Result EthLib.Base.Fork := A.helper fork
def A.helper (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
end
@[export eth_x]
def xExport (fork : ByteArray) : Result EthLib.Base.Fork := A.decode fork
"""
        self.assertEqual(self.run_check({"X/Exports/X.lean": source}), [])

    def test_qualified_helper_from_an_open_namespace(self):
        source = """\
namespace Outer.Inner
section
def helper (fork : ByteArray) : Result EthLib.Base.Fork := forkUpTo .glamsterdam fork
end
end Outer.Inner

open Outer
@[export eth_y]
def yExport (fork : ByteArray) : Result EthLib.Base.Fork := Inner.helper fork
"""
        self.assertEqual(self.run_check({"X/Exports/Y.lean": source}), [])

    def test_uncapped_reader_fails(self):
        problems = self.run_check({"X/Exports/C.lean": UNCAPPED})
        self.assertEqual(len(problems), 2)
        self.assertIn("cExport reads a fork name without a cap", problems[0])
        self.assertIn("export cExport takes a fork but never caps it", problems[1])

    def test_allowlisted_reader_passes(self):
        allowlist = "EthLib/X/Exports/C.lean cExport: the rule is the same at every fork\n"
        self.assertEqual(self.run_check({"X/Exports/C.lean": UNCAPPED}, allowlist), [])

    def test_entry_without_reason_fails(self):
        problems = self.run_check(
            {"X/Exports/C.lean": UNCAPPED}, "EthLib/X/Exports/C.lean cExport:\n"
        )
        self.assertTrue(any("path name: reason" in p for p in problems))

    def test_stale_entry_fails(self):
        problems = self.run_check(
            {"X/Exports/A.lean": CAPPED}, "EthLib/X/Exports/A.lean aExport: no longer needed\n"
        )
        self.assertEqual(len(problems), 1)
        self.assertIn("remove the entry", problems[0])

    def test_export_with_a_fork_and_no_cap_fails(self):
        problems = self.run_check({"X/Exports/D.lean": NO_READER})
        self.assertEqual(len(problems), 1)
        self.assertIn("export dExport takes a fork but never caps it", problems[0])

    def test_readers_and_proofs_are_skipped(self):
        files = {"Base/Exports.lean": UNCAPPED, "X/Proofs/C.lean": UNCAPPED}
        self.assertEqual(self.run_check(files), [])

    def test_repository_passes(self):
        self.assertEqual(cap.check(HERE.parent), [])


if __name__ == "__main__":
    unittest.main()
