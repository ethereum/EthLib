"""Test the walk that lists the outside modules of LeanVMExports."""

import json
import tempfile
import unittest
from pathlib import Path

from leanvm_deps import LEANVM_ROOT, outside_modules


def ilean(build: Path, module: str, imports: list[tuple[str, bool]]) -> None:
    """Write the `.ilean` file of a module, with its imports and whether each is `meta`."""
    path = build / "lib" / "lean" / Path(*module.split(".")).with_suffix(".ilean")
    path.parent.mkdir(parents=True, exist_ok=True)
    direct = [[name, False, False, meta] for name, meta in imports]
    path.write_text(json.dumps({"version": 5, "module": module, "directImports": direct}))


class OutsideModulesTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        # A git package with a quoted name in a subdirectory of its clone, and a path package.
        entries = [
            {"name": "«lean-vm»", "type": "git", "subDir": "formal/Statement"},
            {"name": "fields", "type": "path", "dir": "vendor/fields"},
        ]
        (self.root / "lake-manifest.json").write_text(json.dumps({"packages": entries}))
        self.ethlib = self.root / ".lake" / "build"
        self.statement = self.root / ".lake/packages/lean-vm/formal/Statement/.lake/build"
        self.fields = self.root / "vendor/fields/.lake/build"

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def test_the_walk(self) -> None:
        verifier = "EthLib.Cryptography.Xmss.Verify"
        ilean(
            self.ethlib,
            LEANVM_ROOT,
            [(verifier, False), ("EthLib.Meta", True), ("Fields.Word", False)],
        )
        # The root reaches the leanXMSS scheme through the specification.
        ilean(self.ethlib, verifier, [("Init", False), ("Statement.LeanXmss", False)])
        # A meta import of EthLib is not followed, so its outside import does not count.
        ilean(self.ethlib, "EthLib.Meta", [("Fields.Unused", False)])
        # A meta import outside EthLib is followed; the toolchain is left out.
        ilean(self.statement, "Statement.LeanXmss", [("Fields.Tactic", True), ("Lean.Elab", False)])
        ilean(self.fields, "Fields.Word", [])
        ilean(self.fields, "Fields.Tactic", [("Lake.Util", True)])
        self.assertEqual(
            outside_modules(self.root),
            [
                ("Fields.Tactic", self.fields.resolve()),
                ("Fields.Word", self.fields.resolve()),
                ("Statement.LeanXmss", self.statement.resolve()),
            ],
        )

    def test_a_module_without_metadata_fails(self) -> None:
        ilean(self.ethlib, LEANVM_ROOT, [("Statement.Missing", False)])
        with self.assertRaises(SystemExit) as raised:
            outside_modules(self.root)
        self.assertEqual(
            str(raised.exception),
            "Statement.Missing: no build directory holds Statement/Missing.ilean; "
            "build the exports",
        )

    def test_mismatched_metadata_fails(self) -> None:
        ilean(self.ethlib, LEANVM_ROOT, [("Statement.Sig", False)])
        ilean(self.statement, "Statement.Sig", [])
        path = self.statement / "lib/lean/Statement/Sig.ilean"
        path.write_text(json.dumps({"version": 4, "module": "Statement.Sig", "directImports": []}))
        with self.assertRaises(SystemExit) as raised:
            outside_modules(self.root)
        self.assertEqual(
            str(raised.exception),
            f"{path.resolve()}: unsupported or mismatched Lean import metadata",
        )


if __name__ == "__main__":
    unittest.main()
