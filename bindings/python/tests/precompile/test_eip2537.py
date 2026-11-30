"""The BLS12-381 precompiles against the vectors of EIP-2537."""

from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.precompiles import run
from json_values import as_int, as_list, as_object, as_str, load
from raising import raises

from .bls_faults import first_fault
from .forks import ends

# The fork that adds the precompile, pectra, and the latest fork: no fork in between changes it.
FORKS = ends("pectra")

# The cases of EIP-2537, keyed by file, except the MSM cases with more than 8 pairs.
#
# Directory: assets/eip-2537
# Repository: ethereum/EIPs
# Commit: b055feec322fbc37e9d77a393a50b3ff56b31c92
# Licence: CC0-1.0
CASES = as_object(load(Path(__file__).parent / "eips" / "eip2537_cases.json"))

# The address of the precompile that each file tests.
ADDRESS = {
    "add_G1_bls": 0x0B,
    "add_G2_bls": 0x0D,
    "mul_G1_bls": 0x0C,
    "mul_G2_bls": 0x0E,
    "msm_G1_bls": 0x0C,
    "msm_G2_bls": 0x0E,
    "pairing_check_bls": 0x0F,
    "map_fp_to_G1_bls": 0x10,
    "map_fp2_to_G2_bls": 0x11,
}

# The error of the Lean specification for each error that the vectors name.
ERROR = {
    "invalid input length": "invalidInputLength",
    "invalid field element top bytes": "invalidPadding",
    "invalid fp.Element encoding": "invalidFieldElement",
    "invalid point: not on curve": "notOnCurve",
    "g1 point is not in the correct subgroup": "notInSubgroup",
    "g2 point is not in the correct subgroup": "notInSubgroup",
}


def error(variant: str) -> str:
    """The message of a failed call, from the variant of its error."""
    return (
        "EthLib.Execution.Evm.Precompiles.PrecompileError.bls12381 "
        f"(EthLib.Execution.Evm.Precompiles.Bls12381.Bls12381Error.{variant})"
    )


# A failing case lists no gas, so it runs with more than any of these calls costs.
AMPLE_GAS = 10**9

SUCCESS = [
    pytest.param(ADDRESS[name], case, id=f"{name}:{as_str(case, 'Name')}")
    for name, cases in CASES.items()
    if not name.startswith("fail-")
    for case in as_list(cases)
]

FAILURE = [
    pytest.param(ADDRESS[name.removeprefix("fail-")], case, id=f"{name}:{as_str(case, 'Name')}")
    for name, cases in CASES.items()
    if name.startswith("fail-")
    for case in as_list(cases)
]


@pytest.mark.parametrize("address, case", SUCCESS)
@pytest.mark.parametrize("fork", FORKS)
def test_exact_price(fork: str, address: int, case: JsonValue) -> None:
    data, gas = bytes.fromhex(as_str(case, "Input")), as_int(case, "Gas")
    assert run(fork, address, data, gas).hex() == as_str(case, "Expected")


@pytest.mark.parametrize("address, case", SUCCESS)
@pytest.mark.parametrize("fork", FORKS)
def test_one_gas_short(fork: str, address: int, case: JsonValue) -> None:
    data, gas = bytes.fromhex(as_str(case, "Input")), as_int(case, "Gas")
    with raises(ValueError, error(f"outOfGas (cost := {gas}) (gas := {gas - 1})")):
        run(fork, address, data, gas - 1)


@pytest.mark.parametrize("address, case", FAILURE)
@pytest.mark.parametrize("fork", FORKS)
def test_error(fork: str, address: int, case: JsonValue) -> None:
    data = bytes.fromhex(as_str(case, "Input"))
    variant = ERROR[as_str(case, "ExpectedError")]
    # The length error names the length of the input, and the others the faulty element.
    if variant == "invalidInputLength":
        variant = f"{variant} (size := {len(data)})"
    else:
        variant = first_fault(address, data)
        assert variant.startswith(ERROR[as_str(case, "ExpectedError")] + " "), variant
    with raises(ValueError, error(variant)):
        run(fork, address, data, AMPLE_GAS)


# The MSM cases of EIP-2537 with more than 8 pairs, from the same directory.
#
# Files: msm_G1_bls.json, msm_G2_bls.json
# File sha256: 9473ca855509a10238388355093e092fab46d80753e72a64b8c1accba8364f65 (G1)
# File sha256: 198411e8e72830245866ad94e2f743fa2499ffb928ca7c2bd10a18ed842368ef (G2)
#
# Each input repeats one pair, the point at infinity with the scalar 0, from 9 to 149 times.
# So the file keeps that pair once per precompile, and each case keeps its pair count.
# The cases price the discount table of EIP-2537, which the smaller cases do not reach.
LARGE_MSM = as_object(load(Path(__file__).parent / "eips" / "eip2537_msm_repeated.json"))

LARGE = [
    pytest.param(
        ADDRESS[name],
        bytes.fromhex(as_str(group, "Pair")) * as_int(case, "Count"),
        case,
        id=f"{name}:{as_str(case, 'Name')}",
    )
    for name, group in LARGE_MSM.items()
    for case in as_list(group, "Cases")
]


def test_large_msm_count() -> None:
    # 141 cases for each group, one for each pair count from 9 to 149.
    for name, size in (("msm_G1_bls", 160), ("msm_G2_bls", 288)):
        group = LARGE_MSM[name]
        assert len(bytes.fromhex(as_str(group, "Pair"))) == size
        assert [as_int(c, "Count") for c in as_list(group, "Cases")] == list(range(9, 150))


@pytest.mark.parametrize("address, data, case", LARGE)
@pytest.mark.parametrize("fork", FORKS)
def test_large_msm_exact_price(fork: str, address: int, data: bytes, case: JsonValue) -> None:
    assert run(fork, address, data, as_int(case, "Gas")).hex() == as_str(case, "Expected")


@pytest.mark.parametrize("address, data, case", LARGE)
@pytest.mark.parametrize("fork", FORKS)
def test_large_msm_one_gas_short(fork: str, address: int, data: bytes, case: JsonValue) -> None:
    gas = as_int(case, "Gas")
    with raises(ValueError, error(f"outOfGas (cost := {gas}) (gas := {gas - 1})")):
        run(fork, address, data, gas - 1)
