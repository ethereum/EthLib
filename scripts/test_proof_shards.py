"""Unit tests for the proof sharding and disjoint artifact staging script."""

import tempfile
import unittest
from pathlib import Path

from proof_shards import (
    ROOT,
    SHARDS,
    WORKFLOW,
    check_partition,
    matrix_shards,
    module_of_artifact,
    owner_of_module,
    shard_targets,
    stage_owner,
)


class ProofShardsTests(unittest.TestCase):
    def test_real_repository_partition_is_complete_and_disjoint(self) -> None:
        self.assertEqual(check_partition(ROOT), [])
        for shard in SHARDS:
            targets = shard_targets(ROOT, shard)
            self.assertTrue(targets, shard)
            for target in targets:
                self.assertEqual(owner_of_module(target), shard)

    def test_shards_in_the_order_of_the_table(self) -> None:
        self.assertEqual(
            SHARDS,
            (
                "base-ser-net",
                "crypto-pq",
                "crypto-core",
                "execution",
                "consensus-forkchoice",
                "consensus-rest",
            ),
        )

    def test_owner_of_each_kind_of_module(self) -> None:
        owners = {
            "EthLib.Proofs": "build",
            "EthLib.Cryptography.Proofs": "build",
            "EthLib.Consensus.Proofs": "build",
            "EthLib.Engine.Proofs": "build",
            "EthLib.Engine.Proofs.Jwt": "build",
            "EthLib.Base.Proofs.HexDigits": "spec-exports",
            "EthLib.Base.Proofs": "base-ser-net",
            "EthLib.Networking.Proofs.Noise": "base-ser-net",
            "EthLib.Cryptography.Proofs.Xmss": "crypto-pq",
            "EthLib.Cryptography.Proofs.SphincsPlus": "crypto-pq",
            "EthLib.Cryptography.Proofs.Aes": "crypto-core",
            "EthLib.Execution.Proofs": "execution",
            # A prefix matches the start of a name, so it covers a name that only begins like it.
            "EthLib.Consensus.Proofs.ForkChoiceNetworkModel": "consensus-forkchoice",
            "EthLib.Consensus.Proofs.DirectSafety.Apriori": "consensus-forkchoice",
            "EthLib.Consensus.Proofs.Types": "consensus-rest",
            "EthLib.Base.Bytes": "spec-exports",
        }
        self.assertEqual({module: owner_of_module(module) for module in owners}, owners)

    def test_an_unknown_shard_is_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, r"\Aunknown proof shard: build\Z"):
            shard_targets(ROOT, "build")

    def test_targets_come_through_the_umbrellas_in_import_order(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            modules = {
                "EthLib.Proofs": ["EthLib.Base.Proofs", "EthLib.Consensus.Proofs"],
                "EthLib.Consensus.Proofs": [
                    "EthLib.Consensus.Proofs.Types",
                    "EthLib.Consensus.Proofs.ForkChoice",
                    "EthLib.Consensus.Proofs.Accessors",
                ],
            }
            for module, imported in modules.items():
                path = root / Path(*module.split(".")).with_suffix(".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("".join(f"import {name}\n" for name in imported), encoding="utf-8")
            self.assertEqual(
                {shard: shard_targets(root, shard) for shard in SHARDS},
                {
                    "base-ser-net": ["EthLib.Base.Proofs"],
                    "crypto-pq": [],
                    "crypto-core": [],
                    "execution": [],
                    "consensus-forkchoice": ["EthLib.Consensus.Proofs.ForkChoice"],
                    "consensus-rest": [
                        "EthLib.Consensus.Proofs.Types",
                        "EthLib.Consensus.Proofs.Accessors",
                    ],
                },
            )

    def test_the_workflow_matrix_lists_every_shard_in_order(self) -> None:
        workflow = "jobs:\n  proofs:\n    strategy:\n      matrix:\n        shard:\n"
        shards = "".join(f"          - {shard}\n" for shard in SHARDS)
        self.assertEqual(matrix_shards(workflow + shards + "    env:\n"), list(SHARDS))
        self.assertEqual(
            matrix_shards(workflow + shards.replace("          - crypto-pq\n", "")),
            [shard for shard in SHARDS if shard != "crypto-pq"],
        )
        self.assertIsNone(matrix_shards("jobs: {}\n"))

    def test_a_matrix_that_differs_from_the_table_fails_the_check(self) -> None:
        workflow = (ROOT / WORKFLOW).read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / WORKFLOW).parent.mkdir(parents=True)
            (root / WORKFLOW).write_text(
                workflow.replace("          - crypto-pq\n", ""), encoding="utf-8"
            )
            (root / "EthLib").mkdir()
            (root / "EthLib/Proofs.lean").write_text(
                "import EthLib.Cryptography.Proofs\n", encoding="utf-8"
            )
            (root / "EthLib/Cryptography").mkdir()
            (root / "EthLib/Cryptography/Proofs.lean").write_text(
                "".join(f"import EthLib.Cryptography.Proofs.{name}\n" for name in ("Xmss", "Aes")),
                encoding="utf-8",
            )
            missing = sorted(shard for shard in SHARDS if shard != "crypto-pq")
            self.assertEqual(
                check_partition(root),
                [
                    f"the shard matrix of {WORKFLOW} lists {missing}, expected {sorted(SHARDS)}",
                    "shard base-ser-net has no targets",
                    "shard execution has no targets",
                    "shard consensus-forkchoice has no targets",
                    "shard consensus-rest has no targets",
                ],
            )

    def test_the_order_of_the_matrix_and_a_missing_workflow(self) -> None:
        workflow = (ROOT / WORKFLOW).read_text(encoding="utf-8")
        swapped = workflow.replace(
            "          - crypto-pq\n          - crypto-core\n",
            "          - crypto-core\n          - crypto-pq\n",
        )
        self.assertNotEqual(swapped, workflow)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "EthLib").mkdir()
            (root / "EthLib/Proofs.lean").write_text("", encoding="utf-8")
            problems = [problem for problem in check_partition(root) if "matrix" in problem]
            self.assertEqual(problems, [f"{WORKFLOW} has no shard matrix"])
            (root / WORKFLOW).parent.mkdir(parents=True)
            (root / WORKFLOW).write_text(swapped, encoding="utf-8")
            self.assertEqual([p for p in check_partition(root) if "matrix" in p], [])

    def test_module_of_artifact_handles_multi_suffix_lake_files(self) -> None:
        self.assertEqual(
            module_of_artifact(Path("lib/lean/EthLib/Base/Proofs/Bytes.olean.private.hash")),
            "EthLib.Base.Proofs.Bytes",
        )
        self.assertEqual(
            module_of_artifact(Path("ir/EthLib/Base/Exports/Echo.c.o.export.trace")),
            "EthLib.Base.Exports.Echo",
        )
        self.assertEqual(module_of_artifact(Path("lib/lean/EthLib.olean")), "EthLib")
        self.assertIsNone(module_of_artifact(Path("lib/libEthLib_EthLib_Exports.a")))
        self.assertIsNone(module_of_artifact(Path("ethlib-module-times.json")))

    def test_stage_owner_produces_pairwise_disjoint_sets_and_skips_setup_and_bin(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build = root / "build"
            files = [
                "lib/lean/EthLib/Base/Bytes.olean",
                "ir/EthLib/Base/Exports/Echo.c.o.export",
                "lib/lean/EthLib/Base/Proofs/Exports/PyValue.olean",
                "lib/lean/EthLib/Base/Proofs/Bytes.olean",
                "ir/EthLib/Base/Proofs/Bytes.setup.json",
                "ir/EthLib/Base/Proofs/Bytes.irsetup.json",
                "lib/lean/EthLib/Cryptography/Proofs/Xmss/Encoding.olean",
                "lib/lean/EthLib/Cryptography/Proofs/Aes/Block.olean",
                "lib/lean/EthLib/Execution/Proofs/Blocks/DaoFork.olean",
                "lib/lean/EthLib/Consensus/Proofs/ForkChoice/Ghost.olean",
                "lib/lean/EthLib/Consensus/Proofs/Transition/Epochs.olean",
                "lib/lean/EthLib/Engine/Proofs/Jwt.olean",
                "bin/check-decls",
            ]
            for rel in files:
                path = build / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(rel, encoding="utf-8")

            seen: dict[Path, str] = {}
            for owner in ("spec-exports", *SHARDS):
                out = root / f"out-{owner}"
                stage_owner(build, out, owner)
                for staged in out.rglob("*"):
                    if staged.is_dir():
                        continue
                    rel = staged.relative_to(out)
                    self.assertNotIn(rel, seen, f"overlap on {rel}")
                    self.assertFalse(rel.name.endswith(".setup.json"))
                    self.assertFalse(rel.name.endswith(".irsetup.json"))
                    self.assertNotEqual(rel.parts[0], "bin")
                    seen[rel] = owner

            self.assertEqual(seen[Path("lib/lean/EthLib/Base/Bytes.olean")], "spec-exports")
            self.assertEqual(
                seen[Path("lib/lean/EthLib/Base/Proofs/Exports/PyValue.olean")], "spec-exports"
            )
            self.assertEqual(seen[Path("lib/lean/EthLib/Base/Proofs/Bytes.olean")], "base-ser-net")
            self.assertEqual(
                seen[Path("lib/lean/EthLib/Cryptography/Proofs/Xmss/Encoding.olean")], "crypto-pq"
            )
            self.assertEqual(
                seen[Path("lib/lean/EthLib/Cryptography/Proofs/Aes/Block.olean")], "crypto-core"
            )
            self.assertEqual(
                seen[Path("lib/lean/EthLib/Execution/Proofs/Blocks/DaoFork.olean")], "execution"
            )
            self.assertEqual(
                seen[Path("lib/lean/EthLib/Consensus/Proofs/ForkChoice/Ghost.olean")],
                "consensus-forkchoice",
            )
            self.assertEqual(
                seen[Path("lib/lean/EthLib/Consensus/Proofs/Transition/Epochs.olean")],
                "consensus-rest",
            )
            self.assertNotIn(Path("lib/lean/EthLib/Engine/Proofs/Jwt.olean"), seen)


if __name__ == "__main__":
    unittest.main()
