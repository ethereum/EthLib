"""P256VERIFY against every vector of EIP-7951."""

from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.precompiles import run
from json_values import as_list, as_str, load
from raising import raises

from .forks import ends

# `eip7951_cases.json` holds every case of the test vectors of EIP-7951.
#
# File: assets/eip-7951/test-vectors.json
# Repository: ethereum/EIPs
# Commit: edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d
#
# The EIP derives them from a Wycheproof set.
#
# File: ecdsa_secp256r1_sha256_p1363_test.json
# Repository: C2SP/wycheproof
# Licence: Apache 2.0 (scripts/Apache-2.0.txt)
#
# Each case runs with the price, 6900 gas.
# The EIP lists 3450 gas, the price of an earlier draft, so that field is dropped.

# The fork that adds the precompile, fusaka, and the latest fork: no fork in between changes it.
FORKS = ends("fusaka")

CASES = as_list(load(Path(__file__).parent / "eips" / "eip7951_cases.json"))


@pytest.mark.parametrize("case", CASES, ids=[as_str(case, "Name") for case in CASES])
@pytest.mark.parametrize("fork", FORKS)
def test_vector(fork: str, case: JsonValue) -> None:
    # A valid signature gives the word 1, and every invalid input gives empty output.
    data = bytes.fromhex(as_str(case, "Input"))
    assert run(fork, 0x100, data, 6900).hex() == as_str(case, "Expected")


@pytest.mark.parametrize("fork", FORKS)
def test_out_of_gas(fork: str) -> None:
    with raises(
        ValueError,
        (
            "EthLib.Execution.Evm.Precompiles.PrecompileError.p256Verify "
            "(EthLib.Execution.Evm.Precompiles.P256Verify.P256VerifyError.outOfGas "
            "(cost := 6900) (gas := 6899))"
        ),
    ):
        run(fork, 0x100, bytes.fromhex(as_str(CASES[0], "Input")), 6899)
