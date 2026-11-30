"""The point evaluation precompile against the `verify_kzg_proof` vectors of this repository."""

import hashlib
from pathlib import Path

import pytest

import yaml_values
from ethlib.precompiles import run
from json_values import as_object, as_str
from raising import raises

from .forks import ends

# Each vector of `tests/cryptography/kzg/verify_kzg_proof` becomes a 192-byte call:
#
#     versioned_hash: 32 | z: 32 | y: 32 | commitment: 48 | proof: 48
#
# The versioned hash is `0x01`, then the last 31 bytes of SHA-256 of the commitment (EIP-4844).
#
# A proof that verifies gives the two words `FIELD_ELEMENTS_PER_BLOB` and `BLS_MODULUS`.
# A proof that fails, or an input that does not decode, makes the call fail.
# The test checks that the call fails with the error that names the reason.

# The fork that adds the precompile, dencun, and the latest fork: no fork in between changes it.
FORKS = ends("dencun")

VECTORS = Path(__file__).parents[4] / "tests" / "cryptography" / "kzg" / "verify_kzg_proof"

CASES = sorted(path.name for path in VECTORS.iterdir() if path.is_dir())

BLS_MODULUS = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001

SUCCESS = (4096).to_bytes(32, "big") + BLS_MODULUS.to_bytes(32, "big")


def versioned_hash(commitment: bytes) -> bytes:
    return b"\x01" + hashlib.sha256(commitment).digest()[1:]


def call_data(name: str) -> tuple[bytes, bool | None]:
    """The call data built from the vector, and whether its proof verifies."""
    data = yaml_values.load(VECTORS / name / "data.yaml")
    fields = {
        key: bytes.fromhex(as_str(value)[2:]) for key, value in as_object(data, "input").items()
    }
    commitment = fields["commitment"]
    # The output is true or false for a proof that decodes, and null for an input that does not.
    verifies = as_object(data)["output"]
    if verifies is not None and not isinstance(verifies, bool):
        raise TypeError(f"expected a boolean or null output, got {verifies!r}")
    return (
        versioned_hash(commitment) + fields["z"] + fields["y"] + commitment + fields["proof"],
        verifies,
    )


def test_found_vectors() -> None:
    assert len(CASES) == 122


# The error of the Lean specification for each kind of failing vector of the right length.
ERROR = {
    "invalid_commitment": "invalidCommitment",
    "invalid_z": "invalidFieldElement",
    "invalid_y": "invalidFieldElement",
    "invalid_proof": "invalidProof",
    "incorrect_proof": "proofRejected",
}


def error(variant: str) -> str:
    """The message of a failed call, from the variant of its error."""
    return (
        "EthLib.Execution.Evm.Precompiles.PrecompileError.pointEvaluation "
        f"(EthLib.Execution.Evm.Precompiles.PointEvaluation.PointEvaluationError.{variant})"
    )


def expected_error(name: str, data: bytes) -> str:
    """The error of the Lean specification for a vector whose call fails, with its values."""
    if len(data) != 192:
        return f"invalidInputLength (size := {len(data)})"
    (kind,) = [kind for kind in ERROR if f"_case_{kind}_" in name]
    # The call data is the versioned hash, z, y, the commitment and the proof, in that order.
    value = {
        "invalid_commitment": f"(commitment := 0x{data[96:144].hex()})",
        "invalid_z": f"(value := {int.from_bytes(data[32:64], 'big')})",
        "invalid_y": f"(value := {int.from_bytes(data[64:96], 'big')})",
        "invalid_proof": f"(proof := 0x{data[144:192].hex()})",
        "incorrect_proof": None,
    }[kind]
    return ERROR[kind] if value is None else f"{ERROR[kind]} {value}"


@pytest.mark.parametrize("name", CASES)
@pytest.mark.parametrize("fork", FORKS)
def test_vector(fork: str, name: str) -> None:
    data, verifies = call_data(name)
    if verifies is True:
        assert run(fork, 0x0A, data, 50000) == SUCCESS
    else:
        with raises(ValueError, error(expected_error(name, data))):
            run(fork, 0x0A, data, 50000)


@pytest.mark.parametrize("fork", FORKS)
def test_versioned_hash_mismatch(fork: str) -> None:
    # Flip the version byte of a call whose proof verifies.
    data, _ = call_data("verify_kzg_proof_case_correct_proof_0_0")
    with raises(
        ValueError,
        (
            "EthLib.Execution.Evm.Precompiles.PrecompileError.pointEvaluation "
            "(EthLib.Execution.Evm.Precompiles.PointEvaluation.PointEvaluationError."
            f"versionedHashMismatch (expected := 0x{versioned_hash(data[96:144]).hex()}) "
            f"(actual := 0x02{data[1:32].hex()}))"
        ),
    ):
        run(fork, 0x0A, b"\x02" + data[1:], 50000)


@pytest.mark.parametrize("fork", FORKS)
def test_out_of_gas(fork: str) -> None:
    data, _ = call_data("verify_kzg_proof_case_correct_proof_0_0")
    with raises(
        ValueError,
        (
            "EthLib.Execution.Evm.Precompiles.PrecompileError.pointEvaluation "
            "(EthLib.Execution.Evm.Precompiles.PointEvaluation.PointEvaluationError.outOfGas "
            "(cost := 50000) (gas := 49999))"
        ),
    ):
        run(fork, 0x0A, data, 49999)
    # The gas is checked before the call data is decoded.
    with raises(
        ValueError,
        (
            "EthLib.Execution.Evm.Precompiles.PrecompileError.pointEvaluation "
            "(EthLib.Execution.Evm.Precompiles.PointEvaluation.PointEvaluationError.outOfGas "
            "(cost := 50000) (gas := 49999))"
        ),
    ):
        run(fork, 0x0A, bytes(192), 49999)


@pytest.mark.parametrize("size", [0, 191, 193])
@pytest.mark.parametrize("fork", FORKS)
def test_invalid_length(fork: str, size: int) -> None:
    with raises(ValueError, error(f"invalidInputLength (size := {size})")):
        run(fork, 0x0A, bytes(size), 50000)
