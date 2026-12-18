"""Unit tests for the choice of Mathlib cache modules and the check of build logs."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from mathlib_cache import PACKAGES, ROOT, built_cached_modules, header, lean_files, needed_modules


def write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def manifest(*names: str) -> str:
    return json.dumps({"packages": [{"name": name} for name in names]})


class MathlibCacheTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        packages = self.root / PACKAGES
        # The workspace pins Mathlib, the package batteries that it requires, and VCVio.
        # The cache holds the first two, and not VCVio.
        write(self.root / "lake-manifest.json", manifest("mathlib", "batteries", "VCVio"))
        write(packages / "mathlib" / "lake-manifest.json", manifest("batteries"))
        write(packages / "mathlib" / "Mathlib.lean", "module\n")
        write(packages / "mathlib" / "Mathlib" / "Order" / "Basic.lean", "module\n")
        write(packages / "batteries" / "Batteries" / "Data" / "UInt.lean", "module\n")
        write(packages / "VCVio" / "VCVio.lean", "module\npublic import VCVio.Oracle\n")
        write(
            packages / "VCVio" / "VCVio" / "Oracle.lean",
            "module\n\npublic import Mathlib.Data.Fintype.Card -- a comment\nimport VCVio.Prob\n",
        )
        write(
            packages / "VCVio" / "VCVio" / "Prob.lean", "module\nimport all Batteries.Data.List\n"
        )

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def needed(self, *headers: str) -> list[str]:
        files = []
        for index, text in enumerate(headers):
            path = self.root / "EthLib" / f"File{index}.lean"
            write(path, text)
            files.append(path)
        return needed_modules(self.root, files)

    def test_direct_imports_of_cached_packages(self) -> None:
        self.assertEqual(
            self.needed(
                "module\n\npublic import Mathlib.Order.Basic\nimport Batteries.Data.UInt\n"
                "import EthLib.Base.Bytes\npublic import Std.Data.HashMap\n"
            ),
            ["Batteries.Data.UInt", "Mathlib.Order.Basic"],
        )

    def test_imports_of_an_uncached_package_are_followed(self) -> None:
        self.assertEqual(
            self.needed("module\npublic import VCVio\n"),
            ["Batteries.Data.List", "Mathlib.Data.Fintype.Card"],
        )

    def test_imports_after_the_header_and_in_comments_do_not_count(self) -> None:
        self.assertEqual(
            self.needed(
                "module\n/- import Mathlib.Order.Basic -/\n-- import Batteries.Data.UInt\n"
                "public import Mathlib\n\ndef x := 1\n-- import VCVio\n"
            ),
            ["Mathlib"],
        )

    def test_a_missing_file_of_an_uncached_package_fails(self) -> None:
        with self.assertRaises(SystemExit) as raised:
            self.needed("module\nimport VCVio.Missing\n")
        self.assertIn("VCVio.Missing", str(raised.exception))

    def test_a_first_component_in_two_packages_fails(self) -> None:
        write(self.root / PACKAGES / "batteries" / "VCVio" / "Clash.lean", "module\n")
        with self.assertRaises(SystemExit) as raised:
            self.needed("module\nimport VCVio\n")
        self.assertIn("several packages", str(raised.exception))

    def test_sibling_packages_use_the_parent_as_source_directory(self) -> None:
        # Lake checks out one package directly and reaches the other through a path dependency.
        packages = self.root / PACKAGES
        entries = [
            {"name": "mathlib"},
            {"name": "spec", "type": "git", "subDir": "formal/Spec"},
            {"name": "security", "type": "path", "dir": ".lake/packages/common/formal/Security"},
        ]
        write(self.root / "lake-manifest.json", json.dumps({"packages": entries}))
        for clone in ("spec", "common"):
            for library in ("Spec", "Security"):
                base = packages / clone / "formal" / library
                write(base / "lakefile.toml", f'[[lean_lib]]\nname = "{library}"\nsrcDir = ".."\n')
                # Only the copy in the chosen package may supply an import.
                write(base / "A.lean", "module\nimport Mathlib.Unused\n")
        write(packages / "common/formal/Security/A.lean", "module\nimport Spec.A\n")
        write(packages / "spec/formal/Spec/A.lean", "module\nimport Mathlib.Order.Basic\n")
        self.assertEqual(self.needed("module\nimport Security.A\n"), ["Mathlib.Order.Basic"])

    def test_a_package_in_a_subdirectory_of_its_clone(self) -> None:
        # A quoted name, a clone subdirectory and a library source directory locate the sources.
        packages = self.root / PACKAGES
        entries = [
            {"name": "mathlib"},
            {"name": "batteries"},
            {"name": "«lean-vm»", "type": "git", "subDir": "formal/Statement"},
        ]
        write(self.root / "lake-manifest.json", json.dumps({"packages": entries}))
        clone = packages / "lean-vm" / "formal"
        write(clone / "Statement" / "lakefile.toml", '[[lean_lib]]\nname = "S"\nsrcDir = ".."\n')
        write(clone / "Statement" / "Sig.lean", "module\npublic import Mathlib.Order.Basic\n")
        self.assertEqual(self.needed("module\nimport Statement.Sig\n"), ["Mathlib.Order.Basic"])

    def test_tracked_lean_files(self) -> None:
        write(self.root / "EthLib" / "A.lean", "module\n")
        write(self.root / "notes.md", "text\n")
        subprocess.run(["git", "-C", str(self.root), "init", "-q"], check=True)
        subprocess.run(["git", "-C", str(self.root), "add", "EthLib", "notes.md"], check=True)
        self.assertEqual(lean_files(self.root), [self.root / "EthLib" / "A.lean"])

    def test_log_check_reports_only_cached_modules(self) -> None:
        log = self.root / "proofs_build.log"
        write(
            log,
            "✔ [1/4] Built Mathlib.Order.Basic (2.1s)\n"
            "✔ [2/4] Built Batteries.Data.UInt:c.o (0.3s)\n"
            "✔ [3/4] Built VCVio.Oracle (4s)\n"
            "✔ [4/4] Built EthLib.Base.Bytes (1s)\n"
            "info: Mathlib.Data.Nat.Basic is up to date\n",
        )
        self.assertEqual(
            built_cached_modules(self.root, [log]),
            [("Batteries.Data.UInt", "batteries"), ("Mathlib.Order.Basic", "mathlib")],
        )

    def test_log_check_passes_a_log_with_no_cached_build(self) -> None:
        log = self.root / "proofs_build.log"
        write(log, "✔ [1/2] Built VCVio.Oracle (4s)\n✔ [2/2] Built EthLib.Base.Bytes (1s)\n")
        self.assertEqual(built_cached_modules(self.root, [log]), [])

    def check_log(self, text: str) -> subprocess.CompletedProcess[str]:
        log = self.root / "proofs_build.log"
        write(log, text)
        script = ROOT / "scripts" / "mathlib_cache.py"
        return subprocess.run(
            [sys.executable, str(script), "--root", str(self.root), "check-log", str(log)],
            capture_output=True,
            text=True,
        )

    def test_check_log_exits_1_and_names_each_cached_build(self) -> None:
        result = self.check_log(
            "✔ [1/2] Built Mathlib.Order.Basic (2.1s)\n✔ [2/2] Built X.Y (1s)\n"
        )
        self.assertEqual(result.returncode, 1)
        self.assertEqual(
            result.stdout.splitlines()[0],
            "::error::Lake built Mathlib.Order.Basic, which the Mathlib cache holds",
        )

    def test_check_log_only_warns_on_another_cached_package(self) -> None:
        result = self.check_log("✔ [1/1] Built Batteries.Data.UInt (1s)\n")
        self.assertEqual(result.returncode, 0)
        self.assertTrue(
            result.stdout.startswith("::warning::Lake built Batteries.Data.UInt of batteries")
        )

    def test_check_log_exits_0_when_no_cached_module_was_built(self) -> None:
        result = self.check_log("✔ [1/1] Built EthLib.Base.Bytes (1s)\n")
        self.assertEqual((result.returncode, result.stdout), (0, ""))

    def test_header_ends_at_the_first_code(self) -> None:
        text = (
            "/- Copyright\n/- nested -/ def x -/\nmodule -- a comment\n\n"
            "public import A.B\n-- import C\nimport all D\n/-! The module doc. -/\n"
            "def y := 1\nimport E\n"
        )
        self.assertEqual(header(text), text[: text.index("def y")])

    def test_header_of_a_file_with_no_code(self) -> None:
        text = "module\npublic import A\n"
        self.assertEqual(header(text), text)


if __name__ == "__main__":
    unittest.main()
