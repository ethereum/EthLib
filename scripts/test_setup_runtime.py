"""Check the inputs to the native build."""

import ast
import json
import os
import platform
import re
import tempfile
import unittest
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace
from typing import Any
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent


# Stands in for setuptools' build_ext, which the script tests lack, and skips the compiler.
class BuildExt(SimpleNamespace):
    def run(self) -> None:
        pass


class SetupRuntimeTests(unittest.TestCase):
    def setUp(self) -> None:
        self.work = tempfile.TemporaryDirectory()
        self.addCleanup(self.work.cleanup)
        self.root = Path(self.work.name)
        self.ir = self.root / ".lake/build/ir"
        self.lean = self.root / ".lake/build/lib/lean"
        tree = ast.parse((ROOT / "setup.py").read_text(encoding="utf-8"))
        helpers: list[ast.stmt] = [
            node
            for node in tree.body
            if isinstance(node, (ast.FunctionDef, ast.ClassDef))
            and node.name
            in (
                "_collect_lean_objects",
                "_should_run_lake",
                "_with_test_exports",
                "_enable_parallel_compile",
                "_native_link_args",
                "_lean_runtime_link",
                "LakeThenBuild",
                "_make_extension",
            )
        ]
        self.assertEqual(len(helpers), 8)
        self.namespace: dict[str, Any] = {
            "json": json,
            "os": os,
            "platform": platform,
            "build_ext": BuildExt,
            "Any": Any,
            "Extension": SimpleNamespace,
            "ThreadPoolExecutor": ThreadPoolExecutor,
            "Path": Path,
            "REPO_ROOT": self.root,
            "LAKE_IR": self.ir,
        }
        exec(compile(ast.Module(body=helpers, type_ignores=[]), "setup.py", "exec"), self.namespace)

    def write_module(self, module: str, imports: Sequence[list[str | bool]] = ()) -> Path:
        path = Path(*module.split("."))
        source = self.root / path.with_suffix(".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text("module\n", encoding="utf-8")
        metadata = self.lean / path.with_suffix(".ilean")
        metadata.parent.mkdir(parents=True, exist_ok=True)
        metadata.write_text(
            json.dumps({"version": 5, "module": module, "directImports": imports}), encoding="utf-8"
        )
        obj = self.ir / path.with_suffix(".c.o.export")
        obj.parent.mkdir(parents=True, exist_ok=True)
        obj.touch()
        return obj

    def collect(self) -> list[str]:
        return self.namespace["_collect_lean_objects"]()

    def test_runtime_walk_keeps_private_and_all_imports_but_skips_meta_closure(self) -> None:
        root = self.write_module(
            "EthLib.Exports",
            [
                ["EthLib.Base.Exports.Probe", True, True, False],
                ["EthLib.Base.Proofs.Laws", False, False, True],
                ["Lean", False, False, False],
            ],
        )
        probe = self.write_module(
            "EthLib.Base.Exports.Probe", [["EthLib.Base.Value", False, False, False]]
        )
        value = self.write_module("EthLib.Base.Value")
        self.write_module(
            "EthLib.Base.Proofs.Laws", [["EthLib.Base.Proofs.Other", False, False, False]]
        )
        self.write_module("EthLib.Base.Proofs.Other")
        self.assertEqual(self.collect(), sorted(map(str, [root, probe, value])))

    def test_depends_lists_headers_runtime_objects_and_archives(self) -> None:
        # Both roots reach the leanXMSS verifier, so the link must keep just one copy of its object.
        verifier = "EthLib.Cryptography.Xmss.Verify"
        shared = self.write_module(verifier, [["Statement.LeanXmss", False, False, False]])
        root = self.write_module("EthLib.Exports", [[verifier, False, False, False]])
        leanvm = "EthLib.Engine.Exports.LeanVM"
        stand_in = "EthLib.Engine.Exports.PyspecStark"
        bindings = self.write_module(leanvm, [[verifier, False, False, False]])
        test_root = self.write_module(stand_in, [[leanvm, False, False, False]])
        archive = self.root / "lib/libgmp.a"
        archive.parent.mkdir()
        archive.touch()
        deps = self.root / "lib/libEthLib_LeanVMDeps.a"
        deps.touch()

        self.namespace["_lean_sysroot"] = lambda: self.root
        self.namespace["LEANVM_ROOT"] = leanvm
        self.namespace["LEANVM_TEST_ROOT"] = stand_in
        self.namespace["LEANVM_DEPS"] = deps
        self.namespace["_leanvm_deps_link"] = lambda archive: ([str(archive)], [])
        for flag, extra in (("0", []), ("1", [test_root])):
            env = {"ETHLIB_SKIP_LAKE": "1", "ETHLIB_TEST_EXPORTS": flag}
            with self.subTest(flag=flag), patch.dict(os.environ, env):
                ext = self.namespace["_make_extension"]()
                ext.library_dirs = []
                ext.runtime_library_dirs = []
                build = self.namespace["LakeThenBuild"](
                    extensions=[ext], build_temp=self.root / "build"
                )
                build.run()
                selected = [root, shared, bindings, *extra]
                objects = [*sorted(map(str, selected)), str(deps), str(archive)]
                self.assertEqual(ext.extra_objects, objects)
                self.assertCountEqual(
                    ext.depends,
                    [
                        "bindings/python/wrappers.h",
                        "bindings/python/docstrings.h",
                        "bindings/python/constructor_tags.h",
                        *objects,
                    ],
                )

    def test_ordinary_proof_import_is_selected_so_the_boundary_check_can_reject_it(self) -> None:
        root = self.write_module(
            "EthLib.Exports", [["EthLib.Base.Proofs.Laws", False, False, False]]
        )
        laws = self.write_module("EthLib.Base.Proofs.Laws")
        self.assertEqual(self.collect(), sorted(map(str, [root, laws])))

    def test_ordinary_import_wins_when_the_same_module_is_also_meta_imported(self) -> None:
        root = self.write_module(
            "EthLib.Exports",
            [
                ["EthLib.Base.Value", False, False, True],
                ["EthLib.Base.Value", False, False, False],
            ],
        )
        value = self.write_module("EthLib.Base.Value")
        self.assertEqual(self.collect(), sorted(map(str, [root, value])))

    def test_unreachable_and_removed_module_objects_do_not_enter_the_link(self) -> None:
        root = self.write_module("EthLib.Exports")
        self.write_module("EthLib.Base.Unreachable")
        self.write_module("EthLib.Base.Removed")
        (self.root / "EthLib/Base/Removed.lean").unlink()
        self.assertEqual(self.collect(), [str(root)])

    def test_missing_runtime_object_fails_instead_of_shortening_the_link(self) -> None:
        self.write_module("EthLib.Exports", [["EthLib.Base.Value", False, False, False]])
        obj = self.write_module("EthLib.Base.Value")
        obj.unlink()
        message = f"runtime Lean object is missing: {obj}"
        with self.assertRaisesRegex(RuntimeError, rf"\A{re.escape(message)}\Z"):
            self.collect()

    def test_missing_runtime_source_fails_instead_of_using_its_stale_object(self) -> None:
        self.write_module("EthLib.Exports", [["EthLib.Base.Value", False, False, False]])
        self.write_module("EthLib.Base.Value")
        source = self.root / "EthLib/Base/Value.lean"
        source.unlink()
        message = f"runtime Lean source is missing: {source}"
        with self.assertRaisesRegex(RuntimeError, rf"\A{re.escape(message)}\Z"):
            self.collect()

    def test_metadata_must_match_the_module_and_supported_schema(self) -> None:
        self.write_module("EthLib.Exports")
        metadata = self.lean / "EthLib/Exports.ilean"
        for changes in [{"version": 4}, {"module": "EthLib.Other"}]:
            with self.subTest(changes=changes):
                data = {"version": 5, "module": "EthLib.Exports", "directImports": []}
                metadata.write_text(json.dumps(data | changes), encoding="utf-8")
                message = f"unsupported or mismatched Lean import metadata: {metadata}"
                with self.assertRaisesRegex(RuntimeError, rf"\A{re.escape(message)}\Z"):
                    self.collect()

    def test_skip_lake_env_controls_lake_invocation(self) -> None:
        should_run = self.namespace["_should_run_lake"]
        with patch.dict(os.environ, {}, clear=True):
            self.assertTrue(should_run())
        with patch.dict(os.environ, {"ETHLIB_SKIP_LAKE": "0"}, clear=True):
            self.assertTrue(should_run())
        with patch.dict(os.environ, {"ETHLIB_SKIP_LAKE": "1"}, clear=True):
            self.assertFalse(should_run())

    def test_only_the_test_flag_builds_and_packages_the_test_exports(self) -> None:
        # Exercise the setup call with the same extension builder as the link tests.
        tree = ast.parse((ROOT / "setup.py").read_text(encoding="utf-8"))
        calls: list[ast.stmt] = [
            node
            for node in tree.body
            if isinstance(node, ast.Expr)
            and isinstance(node.value, ast.Call)
            and isinstance(node.value.func, ast.Name)
            and node.value.func.id == "setup"
        ]
        self.assertEqual(len(calls), 1)
        configure = compile(ast.Module(body=calls, type_ignores=[]), "setup.py", "exec")

        def settings(env: dict[str, str]) -> dict[str, Any]:
            result: dict[str, Any] = {}
            namespace = self.namespace | {"setup": result.update, "find_packages": lambda **_: []}
            with patch.dict(os.environ, env, clear=True):
                exec(configure, namespace)
            return result

        release = settings({})
        disabled = settings({"ETHLIB_TEST_EXPORTS": "0"})
        enabled = settings({"ETHLIB_TEST_EXPORTS": "1"})
        # A wheel build can reuse the other mode's binary and stubs if the directories coincide.
        for config in (release, disabled):
            self.assertNotEqual(
                config["options"]["build"]["build_base"], enabled["options"]["build"]["build_base"]
            )
        for config, tests in ((release, False), (disabled, False), (enabled, True)):
            (ext,) = config["ext_modules"]
            self.assertEqual("bindings/python/test_exports.c" in ext.sources, tests)
            self.assertEqual(("ETHLIB_TEST_EXPORTS", "1") in ext.define_macros, tests)
            excluded = config["exclude_package_data"].get("ethlib.cryptography", [])
            self.assertEqual("_test_exports.pyi" in excluded, not tests)
            self.assertNotIn("_native.pyi", excluded)

    def test_parallel_compile_dispatches_every_source_object(self) -> None:
        compiled: list[tuple[str, str]] = []

        class FakeCompiler:
            def _setup_compile(self, output_dir, macros, include_dirs, sources, depends, post):
                objects = [f"{s}.o" for s in sources]
                build = {f"{s}.o": (s, ".c") for s in sources}
                return macros, objects, post, [], build

            def _get_cc_args(self, pp_opts, debug, pre):
                return []

            def _compile(self, obj, src, ext, cc_args, post, pp_opts):
                compiled.append((obj, src))

            def compile(self, *args, **kwargs):
                raise AssertionError("sequential compile must be replaced")

        compiler = FakeCompiler()
        self.namespace["_enable_parallel_compile"](compiler, 4)
        result = compiler.compile(["a.c", "b.c", "c.c"])
        self.assertEqual(result, ["a.c.o", "b.c.o", "c.c.o"])
        self.assertEqual(sorted(compiled), [("a.c.o", "a.c"), ("b.c.o", "b.c"), ("c.c.o", "c.c")])


if __name__ == "__main__":
    unittest.main()
