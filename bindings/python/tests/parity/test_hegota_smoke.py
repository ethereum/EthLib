"""The state tests of two files of the hegota-devnet-0 release, run at Hegotá."""

import json
from pathlib import Path

import pytest

import archives

from .catalogue import Case
from .runners import check_state_test, state_test_input

ARCHIVE = "execution-specs/tests-hegota-devnet@v0.1.0/fixtures"
BOGOTA = "fixtures/state_tests/for_bogota/bogota"
# The gas of each protocol verifier of EIP-8141, leanSPHINCS and secp256k1.
PROOF = f"{BOGOTA}/eip8141_frame_transactions/proof_frames/protocol_verifier_gas.json"
# An ecrecover that EIP-8151 permits, from each call opcode, in a legacy and a frame transaction.
PERMITTED = f"{BOGOTA}/eip8151_account_code_restricted_ecrecover/account_code/permitted_code.json"


def _cases() -> list[pytest.ParameterSet]:
    """Every case of the two files, when the cache is set."""
    if archives.CACHE is None:
        return []
    root = archives.unpack(ARCHIVE, PROOF, PERMITTED)
    cases = [
        pytest.param(path, ident, id=ident.rpartition("[")[2].removesuffix("]"))
        for path in (PROOF, PERMITTED)
        for ident in json.loads((root / path).read_text())
    ]
    # Files with no case would skip the test in silence, so they fail here.
    if not cases:
        raise LookupError(f"{PROOF} and {PERMITTED} hold no state test")
    return cases


@archives.parametrize(("path", "ident"), _cases)
@pytest.mark.archive(ARCHIVE, PROOF, PERMITTED)
def test_case(archive: Path, path: str, ident: str) -> None:
    # The release names the execution side of Hegotá Bogota, and it follows EthLib's Hegotá.
    # At the provisional fork of the Bogota devnet, its valid frame transactions give another state.
    case = Case("tests-hegota-devnet", "", "Bogota", "state_test", ident, path)
    args, post = state_test_input(archive, case)
    check_state_test(("hegota", *args[1:]), post)
