"""Exercise CI timing and cache commands against a small native Lean library."""

import json
import os
import re
import shutil
import subprocess
import tarfile
import tempfile
import unittest
from pathlib import Path

from ruamel.yaml import YAML

from module_times import parse_logs

ROOT = Path(__file__).resolve().parent.parent

# The fixture takes the settings of each default library from the real lakefile.
# Its roots follow the real tree, so that each library holds modules of its own.
LIBRARY = re.compile(
    r"^(@\[default_target\]\n)?lean_lib «(\w+)» where\n((?:[ \t]+.*\n)*)", re.MULTILINE
)
SETTING = re.compile(
    r"^[ \t]+(requiresModuleSystem|precompileModules|platformIndependent) := (true|false)$",
    re.MULTILINE,
)
FACETS = re.compile(r"defaultFacets\s*:=\s*#\[(.*?)\]")
FACET_NAMES = {"leanArts": "leanArts", "staticExport": "static.export"}
FIXTURE_ROOTS = {
    "EthLib": ["EthLib"],
    "Proofs": ["EthLib.Base.Proofs"],
    "Exports": ["EthLib.Exports"],
    "LeanVMExports": ["EthLib.Engine.Exports.LeanVM"],
}


def default_libraries():
    """Map each default library of `lakefile.lean` to its build settings."""
    text = (ROOT / "lakefile.lean").read_text(encoding="utf-8")
    libraries = {}
    for match in LIBRARY.finditer(text):
        if not match.group(1):
            continue
        settings = dict(SETTING.findall(match.group(3)))
        if facets := FACETS.search(match.group(3)):
            names = re.findall(r"LeanLib\.(\w+)Facet", facets.group(1))
            settings["defaultFacets"] = json.dumps([FACET_NAMES[name] for name in names])
        libraries[match.group(2)] = settings
    return libraries


class BuildPipelineTests(unittest.TestCase):
    def setUp(self):
        self.work = tempfile.TemporaryDirectory()
        self.addCleanup(self.work.cleanup)
        self.root = Path(self.work.name)
        self.project = self.root / "project"
        self.project.mkdir()
        self.logs = self.root / "logs"
        self.logs.mkdir()
        self.build = self.project / ".lake" / "build"
        self.module = "EthLib.Exports.Probe"
        self.source = self.project / "EthLib" / "Exports" / "Probe.lean"
        self.source.parent.mkdir(parents=True)
        shutil.copyfile(ROOT / "lean-toolchain", self.project / "lean-toolchain")
        # Run the workflow's commands with the real production scripts.
        (self.project / "scripts").symlink_to(ROOT / "scripts", target_is_directory=True)
        libraries = default_libraries()
        self.assertEqual(set(libraries), set(FIXTURE_ROOTS))
        lines = ['name = "BuildPipelineTest"', f"defaultTargets = {json.dumps(list(libraries))}"]
        for name, settings in libraries.items():
            lines += [
                "[[lean_lib]]",
                f'name = "{name}"',
                f"roots = {json.dumps(FIXTURE_ROOTS[name])}",
            ]
            lines += [f"{key} = {value}" for key, value in settings.items()]
        (self.project / "lakefile.toml").write_text("\n".join(lines) + "\n", encoding="utf-8")
        (self.project / "EthLib.lean").write_text(
            "module\npublic import EthLib.Base.Value\npublic import EthLib.Base.Other\n",
            encoding="utf-8",
        )
        self.write_spec("Value", 1)
        self.write_spec("Other", 1)
        (self.project / "EthLib" / "Base" / "Proofs.lean").write_text(
            "module\npublic import EthLib.Base.Value\n"
            "public theorem fixtureValue_eq : fixtureValue = 1 := rfl\n",
            encoding="utf-8",
        )
        (self.project / "EthLib" / "Exports.lean").write_text(
            "module\npublic import EthLib.Exports.Probe\n", encoding="utf-8"
        )
        self.write_export(1)
        (self.project / "EthLib" / "Engine" / "Exports").mkdir(parents=True)
        (self.project / "EthLib" / "Engine" / "Exports" / "LeanVM.lean").write_text(
            "module\npublic import EthLib.Base.Value\n", encoding="utf-8"
        )
        with (ROOT / ".github" / "workflows" / "ci.yml").open(encoding="utf-8") as handle:
            self.steps = YAML(typ="safe").load(handle)["jobs"]["build"]["steps"]
        # Keep fixture measurements and summaries apart from the hosting workflow's files.
        self.env = {
            key: value for key, value in os.environ.items() if not key.startswith("BUILD_TIMING_")
        }
        self.env.update(
            BUILD_TIMING_LOG_DIR=str(self.logs),
            BUILD_TIMING_RESULTS=str(self.logs / "results.jsonl"),
            GITHUB_SHA="a" * 40,
            GITHUB_STEP_SUMMARY=str(self.root / "summary.md"),
            LEAN_NUM_THREADS="2",
            # The tests read what Lake compiles and what it leaves in the build directory.
            # With the artifact cache on, Lake can restore a module instead of compiling it.
            LAKE_ARTIFACT_CACHE="false",
        )

    def write_spec(self, name, spare):
        path = self.project / "EthLib" / "Base" / f"{name}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            "module\n"
            f"@[expose] public def fixture{name} : Nat := 1\n"
            f"@[expose] public def spare{name} : Nat := {spare}\n",
            encoding="utf-8",
        )

    def write_export(self, value):
        self.source.write_text(
            "module\n"
            "@[export ethlib_timing_probe]\n"
            f"public def probe (_ : Unit) : UInt64 := {value}\n",
            encoding="utf-8",
        )

    def run_command(self, args):
        run = subprocess.run(
            args,
            cwd=self.project,
            env=self.env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        self.assertEqual(run.returncode, 0, run.stdout)
        return run.stdout

    def step(self, name):
        matches = [step for step in self.steps if step.get("name") == name]
        self.assertEqual(len(matches), 1, f"Missing or repeated CI step: {name}")
        return matches[0]

    def run_step(self, name):
        return self.run_command(["bash", "-euo", "pipefail", "-c", self.step(name)["run"]])

    def test_export_only_edit_is_reported_before_the_cached_proof_build(self):
        baseline_log = self.logs / "baseline.log"
        baseline_log.write_text(
            self.run_command(["lake", "build", "--wfail", "Exports"]), encoding="utf-8"
        )
        baseline = {"schema_version": 1, "commit": None, "modules": parse_logs([baseline_log])}
        self.assertIn(self.module, baseline["modules"])
        (self.build / "ethlib-module-times.json").write_text(json.dumps(baseline), encoding="utf-8")
        self.run_step("keep earlier module times")

        # Change executable export code while the specification and proofs stay untouched.
        self.assertLess(
            self.steps.index(self.step("exports")), self.steps.index(self.step("bindings"))
        )
        self.write_export(2)
        self.run_step("exports")
        self.run_step("proofs")
        samples = parse_logs([self.logs / "exports_build.log"])
        self.assertIn(self.module, samples)
        self.assertNotIn(self.module, parse_logs([self.logs / "proofs_build.log"]))

        self.run_step("build timing report")
        report = (self.logs / "report.md").read_text(encoding="utf-8")
        self.assertIn("| Exports build |", report)
        self.assertIn("`EthLib/Exports/Probe.lean`", report)
        row = next(line for line in report.splitlines() if "`EthLib/Exports/Probe.lean`" in line)
        self.assertNotEqual(row.split("|")[2].strip(), "-")
        table = json.loads((self.logs / "module-times.json").read_text(encoding="utf-8"))
        self.assertEqual(table["modules"][self.module], samples[self.module])

    def test_spec_edit_rebuilds_only_the_proofs_that_import_it(self):
        self.run_command(["lake", "build", "--wfail"])

        # The proof does not import this module.
        self.write_spec("Other", 2)
        unrelated = self.logs / "unrelated.log"
        unrelated.write_text(self.run_command(["lake", "build", "--wfail"]), encoding="utf-8")
        self.assertIn("EthLib.Base.Other", parse_logs([unrelated]))
        self.assertNotIn("EthLib.Base.Proofs", parse_logs([unrelated]))

        # The proof imports this module.
        self.write_spec("Value", 2)
        imported = self.logs / "imported.log"
        imported.write_text(self.run_command(["lake", "build", "--wfail"]), encoding="utf-8")
        self.assertIn("EthLib.Base.Proofs", parse_logs([imported]))

    def test_saved_parent_archive_excludes_setup_files_and_restores_a_warm_build(self):
        self.run_command(["lake", "build", "--wfail"])
        # Include nested paths, spaces, a dangling setup-file symlink, an irsetup file and bin/.
        nested = self.build / "ir" / "a directory"
        nested.mkdir(parents=True)
        setup = nested / "Probe.setup.json"
        setup.write_text('{"path":"/another/runner/EthLib/.lake/build"}', encoding="utf-8")
        (nested / "Probe.irsetup.json").write_text(
            '{"path":"/another/runner/EthLib/.lake/build"}', encoding="utf-8"
        )
        (nested / "Link.setup.json").symlink_to("/another/runner/missing.setup.json")
        bin_dir = self.build / "bin"
        bin_dir.mkdir(parents=True, exist_ok=True)
        (bin_dir / "check-decls").write_text("binary", encoding="utf-8")
        (self.build / "ethlib-module-times.json").write_text(
            json.dumps({"schema_version": 1, "commit": None, "modules": {}}), encoding="utf-8"
        )
        keep = nested / "ordinary.json"
        keep.write_text("{}", encoding="utf-8")

        # Run cleanup only if the workflow actually wires it before cache/save.
        save = self.step("save EthLib build")
        prepare = [step for step in self.steps if step.get("name") == "prepare EthLib cache"]
        if prepare:
            self.assertEqual(self.steps.index(prepare[0]) + 1, self.steps.index(save))
            self.assertEqual(prepare[0]["if"], save["if"])
            self.run_step("prepare EthLib cache")
        paths = save["with"]["path"].splitlines()
        self.assertIn(".lake/build", paths)
        self.assertEqual(self.step("restore EthLib build")["with"]["path"], save["with"]["path"])

        # cacheUtils.resolvePaths returns the parent directory; tar recurses into it.
        archive = self.root / "cache.tar"
        self.run_command(["tar", "-cf", str(archive), "--", ".lake/build"])
        with tarfile.open(archive) as saved:
            names = saved.getnames()
        self.assertEqual([name for name in names if name.endswith(".setup.json")], [])
        self.assertEqual([name for name in names if name.endswith(".irsetup.json")], [])
        self.assertEqual([name for name in names if name.startswith(".lake/build/bin")], [])
        self.assertIn(".lake/build/lib/lean/EthLib/Exports/Probe.olean.private", names)
        self.assertIn(".lake/build/lib/lean/EthLib/Base/Proofs.olean", names)
        self.assertIn(".lake/build/ir/EthLib/Exports/Probe.c.o.export", names)
        self.assertIn(".lake/build/ethlib-module-times.json", names)
        self.assertIn(".lake/build/ir/a directory/ordinary.json", names)

        # Restoring the saved payload must retain Lake's content-hash cache hits.
        # It must do so for every default target.
        shutil.rmtree(self.build)
        self.run_command(["tar", "-xf", str(archive)])
        output = self.run_command(["lake", "--no-build", "build", "--wfail"])
        self.assertIn("All targets up-to-date", output)

    def test_disjoint_shard_staging_merges_into_a_warm_build(self):
        from proof_shards import stage_owner

        self.run_command(["lake", "build", "--wfail"])
        spec_stage = self.root / "stage-spec"
        proof_stage = self.root / "stage-proof"
        self.assertGreater(stage_owner(self.build, spec_stage, "spec-exports"), 0)
        self.assertGreater(stage_owner(self.build, proof_stage, "base-ser-net"), 0)

        spec_files = {p.relative_to(spec_stage) for p in spec_stage.rglob("*") if p.is_file()}
        proof_files = {p.relative_to(proof_stage) for p in proof_stage.rglob("*") if p.is_file()}
        self.assertEqual(spec_files & proof_files, set())

        shutil.rmtree(self.build)
        for staged in (spec_stage, proof_stage):
            shutil.copytree(staged, self.build, dirs_exist_ok=True)
        output = self.run_command(["lake", "--no-build", "build", "--wfail"])
        self.assertIn("All targets up-to-date", output)


if __name__ == "__main__":
    unittest.main()
