"""Accounts, calls and frame transactions at Hegotá, built for the rule tests of its EIPs."""

from collections.abc import Sequence
from typing import Final, NamedTuple

from ethlib.cryptography.keccak import keccak256
from ethlib.cryptography.secp256k1 import sign
from ethlib.execution import transactions
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from frame_transactions import (
    APPROVE_EXECUTION_AND_PAYMENT,
    FRAME_TX_TYPE,
    SECP256K1_VERIFIER,
    Mode,
    claim,
    frame,
    int_bytes,
    signature_hash,
)
from rlp_items import as_int, as_list

from .test_amsterdam import CHAIN_ID, KEY, SENDER, _fee_market

FORK: Final = "hegota"

# EIP-7851, Specification: the ECDSA-enabled and the ECDSA-disabled delegation prefixes.
ENABLED: Final = bytes.fromhex("ef0100")
DISABLED: Final = bytes.fromhex("ef0101")

# A delegate that the cases name.
DELEGATE: Final = b"\xdd" * 20

# The execution limits of the proof frame and of the approving VERIFY frame.
PROOF_LIMIT: Final = 10_000
VERIFY_LIMIT: Final = 50_000


# The block of each run, field by field in the order that the transaction export reads.
# Coinbase zero, gas limit 30000000, number 1, timestamp 1, no difficulty, base fee 1 wei.
# Then a zero RANDAO mix, no excess blob gas, no block hashes and no slot number.
_ENV_FIELDS: Final[list[Item]] = [
    bytes(20),
    int_bytes(30_000_000),
    b"\x01",
    b"\x01",
    b"",
    b"\x01",
    bytes(32),
    b"",
    [],
    b"",
]
_ENV: Final = rlp.encode(_ENV_FIELDS)


def word(value: bytes) -> bytes:
    """A 32-byte word: the bytes left-padded with zeros."""
    return value.rjust(32, b"\0")


class Account(NamedTuple):
    """An account of a pre-state: its address, code and balance."""

    address: bytes
    code: bytes = b""
    balance: int = 0


# The sender of the pre-states, with 1 ether.
FUNDED_SENDER: Final = Account(SENDER, balance=10**18)


def state(*accounts: Account, sender: Account | None = FUNDED_SENDER) -> bytes:
    """The pre-state that `transactions.run` reads: the sender, unless None, then each account."""
    entries: list[Item] = [
        [entry.address, b"", int_bytes(entry.balance), entry.code, []]
        for entry in ([sender] if sender is not None else []) + list(accounts)
    ]
    return rlp.encode(entries)


def call(to: bytes, *, gas: int, data: bytes = b"") -> bytes:
    """A signed type 2 call of no value from the sender, at 1 wei of priority fee per gas."""
    return _fee_market(to, data=data, gas=gas)


def signed(kind: int, fields: Sequence[Item]) -> bytes:
    """The typed transaction of type `kind` with these fields, signed by the sender."""
    signature = sign(KEY, keccak256(bytes([kind]) + rlp.encode(list(fields))))
    r, s, v = signature[:32], signature[32:64], signature[64]
    tail: list[Item] = [int_bytes(v), r.lstrip(b"\0"), s.lstrip(b"\0")]
    return bytes([kind]) + rlp.encode([*fields, *tail])


def run(tx: bytes, pre: bytes, chain_id: int = CHAIN_ID) -> transactions.Run:
    """Run one transaction at Hegotá on the pre-state, on chain 1 unless `chain_id` says."""
    return transactions.run(FORK, chain_id, tx, pre, _ENV)


class AccountAfter(NamedTuple):
    """An account after a run: its nonce, balance, code and non-zero storage."""

    nonce: int
    balance: int
    code: bytes
    storage: dict[int, int]


def account_of(result: transactions.Run, at: bytes) -> AccountAfter:
    """The account at the address after a run; an account that the state lacks fails the test."""
    for found, nonce, balance, code, slots in result.accounts:
        if found == at:
            storage = {int.from_bytes(slot, "big"): value for slot, value in slots}
            return AccountAfter(nonce, balance, code, storage)
    raise AssertionError(f"no account at 0x{at.hex()} after the run")


def has_account(result: transactions.Run, at: bytes) -> bool:
    """Whether the state after a run holds an account at the address."""
    return any(found == at for found, *_ in result.accounts)


def approving_frames(
    *,
    scope: int = APPROVE_EXECUTION_AND_PAYMENT,
    proof: bytes = bytes(65),
    proofs: Sequence[list[Item]] = (),
) -> list[list[Item]]:
    """The sender's secp256k1 proof frame, the frames `proofs`, then the VERIFY frame that approves.

    The VERIFY frame allows the scope.
    The proof is `v || r || s`, or a placeholder of the same length.
    The frames `proofs` go before the VERIFY frame, since proof frames lead the frame list.
    """
    data = claim(word(SENDER)) + proof
    return [
        frame(Mode.PROOF, execution=PROOF_LIMIT, target=SECP256K1_VERIFIER, data=data),
        *proofs,
        frame(Mode.VERIFY, execution=VERIFY_LIMIT, flags=scope),
    ]


def _fields(frames: Sequence[list[Item]], max_fee: int) -> list[Item]:
    """EIP-8141, Payload Encoding: the seven fields, with nonce 0 and a priority fee of 1 wei."""
    return [int_bytes(CHAIN_ID), [], b"", SENDER, list(frames), [int_bytes(max_fee), b"\x01"], []]


def frame_tx(
    frames: Sequence[list[Item]],
    *,
    scope: int = APPROVE_EXECUTION_AND_PAYMENT,
    max_fee: int = 10**16,
    proofs: Sequence[list[Item]] = (),
) -> bytes:
    """The frame transaction of the sender: its approving frames and `proofs`, then these frames."""
    # The signature hash holds the length of each proof, not its bytes.
    unsigned = [*approving_frames(scope=scope, proofs=proofs), *frames]
    signature = sign(KEY, signature_hash(_fields(unsigned, max_fee)))
    # The secp256k1 verifier takes `v || r || s`, and the signer gives `r || s || v`.
    approving = approving_frames(scope=scope, proof=signature[64:] + signature[:64], proofs=proofs)
    return bytes([FRAME_TX_TYPE]) + rlp.encode(_fields([*approving, *frames], max_fee))


class FrameReceipt(NamedTuple):
    """EIP-8141, Receipt Encoding: the status of a frame and the gas it used in each dimension."""

    status: int
    execution: int
    state: int


def frame_receipts(result: transactions.Run) -> list[FrameReceipt]:
    """The frame receipts of a frame transaction's run, without their logs."""
    assert result.receipt[0] == FRAME_TX_TYPE
    payload = rlp.decode(result.receipt[1:])
    return [
        FrameReceipt(as_int(entry, 0), as_int(entry, 1, 0), as_int(entry, 1, 1))
        for entry in as_list(payload, 2)
    ]
