"""Tests of `check_vectors.py` on a small vector tree in a temporary directory."""

import hashlib
import importlib.util
import io
import tarfile
import tempfile
import unittest
from pathlib import Path
from typing import TYPE_CHECKING, override

HERE = Path(__file__).resolve().parent

# Load the check by path: `tests/cryptography` is not a package.
# The type checker resolves it by name instead, since its configuration lists the directory.
if TYPE_CHECKING:
    import check_vectors
else:
    spec = importlib.util.spec_from_file_location("check_vectors", HERE / "check_vectors.py")
    assert spec and spec.loader
    check_vectors = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(check_vectors)


def write_suite(root: Path, name: str, cases: dict[str, bytes]) -> None:
    """One suite: its `data.yaml` files, and a manifest that lists them all."""
    lines = []
    for case, data in cases.items():
        path = root / name / case / "data.yaml"
        path.parent.mkdir(parents=True)
        path.write_bytes(data)
        lines.append(f"{hashlib.sha256(data).hexdigest()}  {case}/data.yaml")
    (root / name / "SHA256SUMS").write_text("\n".join(lines) + "\n")


class CheckLocal(unittest.TestCase):
    @override
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        write_suite(self.root, "bls", {"sign/case_0": b"bls 0"})
        write_suite(self.root, "kzg", {"blob/case_0": b"kzg 0", "blob/case_1": b"kzg 1"})
        write_suite(self.root, "secp256k1", {"verify/case_0": b"secp256k1 0"})
        write_suite(self.root, "secp256r1", {"verify/case_0": b"secp256r1 0"})

    @override
    def tearDown(self) -> None:
        self.tmp.cleanup()

    def errors(self) -> list[str]:
        return check_vectors.check_local(self.root)

    def test_intact_tree_passes(self):
        self.assertEqual(self.errors(), [])

    def test_missing_kzg_manifest_fails(self):
        (self.root / "kzg" / "SHA256SUMS").unlink()
        self.assertEqual(self.errors(), ["kzg/SHA256SUMS: missing, so nothing in kzg is checked"])

    def test_missing_secp256k1_manifest_fails(self):
        (self.root / "secp256k1" / "SHA256SUMS").unlink()
        self.assertEqual(
            self.errors(), ["secp256k1/SHA256SUMS: missing, so nothing in secp256k1 is checked"]
        )

    def test_missing_secp256r1_manifest_fails(self):
        (self.root / "secp256r1" / "SHA256SUMS").unlink()
        self.assertEqual(
            self.errors(), ["secp256r1/SHA256SUMS: missing, so nothing in secp256r1 is checked"]
        )

    def test_missing_both_manifests_fails(self):
        (self.root / "bls" / "SHA256SUMS").unlink()
        (self.root / "kzg" / "SHA256SUMS").unlink()
        self.assertEqual(len(self.errors()), 2)

    def test_missing_suite_fails(self):
        for path in sorted((self.root / "kzg").rglob("*"), reverse=True):
            path.unlink() if path.is_file() else path.rmdir()
        (self.root / "kzg").rmdir()
        self.assertEqual(self.errors(), ["kzg/SHA256SUMS: missing, so nothing in kzg is checked"])

    def test_source_line_is_skipped(self):
        sums = self.root / "kzg" / "SHA256SUMS"
        sums.write_text("# Source: ethereum/consensus-specs at dbc6c68\n" + sums.read_text())
        self.assertEqual(self.errors(), [])

    def test_changed_case_fails(self):
        (self.root / "kzg" / "blob" / "case_0" / "data.yaml").write_bytes(b"changed")
        self.assertEqual(
            self.errors(), ["kzg/blob/case_0/data.yaml: digest differs from SHA256SUMS"]
        )

    def test_unlisted_case_fails(self):
        extra = self.root / "kzg" / "blob" / "case_2" / "data.yaml"
        extra.parent.mkdir()
        extra.write_bytes(b"kzg 2")
        self.assertEqual(self.errors(), ["kzg/blob/case_2/data.yaml: not listed in SHA256SUMS"])

    def test_deleted_case_fails(self):
        (self.root / "kzg" / "blob" / "case_1" / "data.yaml").unlink()
        self.assertEqual(self.errors(), ["kzg/blob/case_1/data.yaml: listed but missing"])

    def test_other_pinned_suite_is_checked(self):
        write_suite(self.root, "sha256", {"digest/case_0": b"sha256 0"})
        (self.root / "sha256" / "digest" / "case_0" / "data.yaml").write_bytes(b"changed")
        self.assertEqual(
            self.errors(), ["sha256/digest/case_0/data.yaml: digest differs from SHA256SUMS"]
        )


class BlsTestsDigests(unittest.TestCase):
    def test_layout_maps_to_pinned_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp) / "bls.tar.gz"
            with tarfile.open(archive, "w:gz") as tar:
                for name, data in (
                    ("./sign/case_0.yaml", b"sign 0"),
                    ("./other_handler/case_0.yaml", b"not pinned"),
                ):
                    info = tarfile.TarInfo(name)
                    info.size = len(data)
                    tar.addfile(info, io.BytesIO(data))
            digests = check_vectors.bls_tests_digests(archive)
        expected = {("bls", "sign/case_0/data.yaml"): hashlib.sha256(b"sign 0").hexdigest()}
        self.assertEqual(digests, expected)


if __name__ == "__main__":
    unittest.main()
