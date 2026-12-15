"""Two accepted transactions from the first joint Hegotá devnet."""

from dataclasses import replace
from pathlib import Path

import pytest

from .catalogue import BOGOTA_DEVNET, HEGOTA_DEVNET, Case
from .runners import FORMAT_RUNNERS, state_test_input

ARCHIVE = "execution-specs/tests-hegota-devnet@v0.1.0/fixtures"
BOGOTA = "fixtures/state_tests/for_bogota/bogota"
PROOF = f"{BOGOTA}/eip8141_frame_transactions/proof_frames/protocol_verifier_gas.json"
PERMITTED = f"{BOGOTA}/eip8151_account_code_restricted_ecrecover/account_code/permitted_code.json"


@pytest.mark.parametrize(
    ("path", "identifier"),
    [
        (
            PROOF,
            "tests/bogota/eip8141_frame_transactions/test_proof_frames.py::"
            "test_protocol_verifier_gas[fork_Bogota-state_test-exact-leansphincs]",
        ),
        (
            PERMITTED,
            "tests/bogota/eip8151_account_code_restricted_ecrecover/test_account_code.py::"
            "test_permitted_code[fork_Bogota-call_opcode_STATICCALL-state_test-delegation-self]",
        ),
    ],
    ids=["exact-leansphincs", "permitted-ecrecover"],
)
@pytest.mark.archive(ARCHIVE, PROOF, PERMITTED)
def test_hegota_accepted_state(archive: Path, path: str, identifier: str) -> None:
    # These fixtures use the Bogota name for the execution layer of Hegotá.
    case = Case(HEGOTA_DEVNET, "", "Bogota", "state_test", identifier, path)
    args, post = state_test_input(archive, case)
    assert args[0] == "hegota"
    old_args, _ = state_test_input(archive, replace(case, suite=BOGOTA_DEVNET))
    assert old_args[0] == "provisional"
    assert "expectException" not in post
    FORMAT_RUNNERS["state_test"](archive, case)
