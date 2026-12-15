"""The exceptions of execution-spec-tests that reject a block, and the errors that match them."""

import re

from transactions.test_inclusion_archive import names_in_block

# The block exceptions of the blockchain tests, by the error of the state transition.
_BLOCK_EXCEPTIONS = {
    "INCORRECT_EXCESS_BLOB_GAS": r"wrongExcessBlobGas",
    "INCORRECT_BLOB_GAS_USED": r"wrongBlobGasUsed",
    "INVALID_REQUESTS": r"wrongRequestsHash",
    "INVALID_DEPOSIT_EVENT_LAYOUT": r"deposit",
    "INVALID_GASLIMIT": r"invalidGasLimit",
    "INVALID_BASEFEE_PER_GAS": r"wrongBaseFee",
    "INVALID_WITHDRAWALS_ROOT": r"wrongWithdrawalsRoot",
    "SYSTEM_CONTRACT_EMPTY": r"systemContractEmpty",
    "SYSTEM_CONTRACT_CALL_FAILED": r"system call to .* failed",
    "RLP_STRUCTURES_ENCODING": r"does not decode|block invalid: encoding",
    "RLP_BLOCK_LIMIT_EXCEEDED": r"blockTooLarge",
    # From Amsterdam, a block carries only the hash of its access list.
    # So a list that breaks a rule of its form shows as a wrong hash.
    "INCORRECT_BLOCK_FORMAT": r"block invalid: encoding|wrongBlockAccessListHash",
    "INVALID_GAS_USED": r"wrongGasUsed",
    "INVALID_BLOCK_ACCESS_LIST": r"wrongBlockAccessListHash|blockAccessList",
    "BLOCK_ACCESS_LIST_GAS_LIMIT_EXCEEDED": r"blockAccessList .*tooManyItems",
    # A header without the field of the hash, or with one too many, does not decode.
    "INVALID_BAL_HASH": r"wrongBlockAccessListHash|block invalid: encoding",
    "INVALID_BLOCK_HASH": r"block invalid: encoding",
}


def names_block_error(exception: str, message: str) -> bool:
    """Whether an error message of the state transition names a fixture exception."""
    kind, _, name = exception.partition(".")
    if kind == "BlockException":
        return name in _BLOCK_EXCEPTIONS and re.search(_BLOCK_EXCEPTIONS[name], message) is not None
    return names_in_block(exception, message)
