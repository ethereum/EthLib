"""The ECRECOVER precompile against the cases of execution-specs."""

from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.precompiles import price, run
from json_values import as_list, as_str, load
from raising import raises

from .forks import FORKS, ends

ADDRESS = 0x01

# The price of every call, from Appendix E of the Yellow Paper, at every fork of the suite.
# EIP-8151 lowers it at Hegotá, which tests/transactions/test_eip8151.py checks.
GAS = 3000

# Every case of `test_precompiles`: the 128-byte input `hash || v || r || s`, and the output.
# They were read from the file's `pytest.param` lists, without running anything.
#
# File: tests/frontier/precompiles/test_ecrecover.py
# Repository: ethereum/execution-specs
# Commit: 391d8a05d5cb182542ac7e7330c858b6ee03f990
# Licence: CC0-1.0
CASES = as_list(load(Path(__file__).resolve().parent / "execution_specs" / "ecrecover_cases.json"))


@pytest.mark.parametrize("fork", FORKS)
def test_price(fork: str) -> None:
    assert price(fork, ADDRESS, b"") == GAS
    assert price(fork, ADDRESS, bytes(1000)) == GAS


@pytest.mark.parametrize("case", CASES, ids=[as_str(c, "id") for c in CASES])
@pytest.mark.parametrize("fork", ends("frontier"))
def test_execution_specs(fork: str, case: JsonValue) -> None:
    data, output = bytes.fromhex(as_str(case, "input")), bytes.fromhex(as_str(case, "output"))
    assert run(fork, ADDRESS, data, GAS) == output


@pytest.mark.parametrize("fork", ends("frontier"))
def test_out_of_gas(fork: str) -> None:
    with raises(
        ValueError,
        (
            "EthLib.Execution.Evm.Precompiles.PrecompileError.ecrecover "
            "(EthLib.Execution.Evm.Precompiles.Ecrecover.EcrecoverError.outOfGas "
            "(cost := 3000) (gas := 2999))"
        ),
    ):
        run(fork, ADDRESS, bytes.fromhex(as_str(CASES[0], "input")), GAS - 1)


def test_trailing_bytes_ignored() -> None:
    case = CASES[0]
    data = bytes.fromhex(as_str(case, "input"))
    assert run("bpo2", ADDRESS, data + b"\x01" * 50, GAS) == bytes.fromhex(as_str(case, "output"))
