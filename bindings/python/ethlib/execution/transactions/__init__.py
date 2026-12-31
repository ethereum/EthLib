"""Transactions of the execution layer, at each fork."""

from typing import NamedTuple

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import TransactionError


def tx_type(fork: str, tx: bytes) -> int:
    """The EIP-2718 type of a transaction, or 0 for a legacy transaction."""
    return _native.tx_type(fork, tx)


def tx_hash(fork: str, tx: bytes) -> bytes:
    """The canonical signature hash of a frame transaction, or Keccak-256 of any other one."""
    return _native.tx_hash(fork, tx)


def personal_digest(message: bytes) -> bytes:
    """The digest that eth_sign signs: Keccak-256 of the ERC-191 signed data of version 0x45."""
    return _native.personal_digest(message)


def recover_sender(fork: str, tx: bytes) -> bytes:
    """The address of the sender that the signature of a transaction recovers."""
    return _native.tx_recover_sender(fork, tx)


def intrinsic_gas(fork: str, tx: bytes) -> int:
    """The intrinsic gas of a transaction, without the call data floor of EIP-7623."""
    return _native.tx_intrinsic_gas(fork, tx)


def network_check(fork: str, network: bytes) -> bytes:
    """Check the network form of a blob transaction, and return the transaction alone."""
    return _native.tx_network_check(fork, network)


def elided_check(fork: str, network: bytes) -> bytes:
    """Check the counts and hashes of an elided form of eth/72, and return the transaction alone."""
    return _native.tx_elided_check(fork, network)


class Checked(NamedTuple):
    """The sender and the intrinsic gas of a transaction that passes the checks."""

    sender: bytes
    intrinsic_gas: int


def check(fork: str, chain_id: int, tx: bytes) -> Checked:
    """Check a transaction alone, on the chain `chain_id`."""
    return Checked(*_native.tx_check(fork, chain_id, tx))


class Settlement(NamedTuple):
    """Where the wei of the gas limit of a transaction go, once it has run."""

    gas_used: int
    sender_refund: int
    priority_fee: int
    burned: int


class Included(NamedTuple):
    """The sender, the price per gas and the blob gas of a transaction that may enter its block."""

    sender: bytes
    gas_price: int
    blob_gas_used: int


def check_in_block(
    fork: str,
    chain_id: int,
    tx: bytes,
    state: bytes,
    *,
    gas_limit: int,
    gas_used: int,
    blob_gas_used: int,
    base_fee: int,
    excess_blob_gas: int,
) -> Included:
    """Check that a transaction may enter its block, against a state in the form of `state_root`."""
    return Included(
        *_native.tx_check_in_block(
            fork,
            chain_id,
            tx,
            state,
            gas_limit,
            gas_used,
            blob_gas_used,
            base_fee,
            excess_blob_gas,
        )
    )


def check_frame_in_block(
    fork: str,
    chain_id: int,
    tx: bytes,
    state: bytes,
    *,
    gas_limit: int,
    execution_gas_used: int,
    state_gas_used: int,
    blob_gas_used: int,
    base_fee: int,
    excess_blob_gas: int,
) -> Included:
    """
    Check inclusion of a Hegotá frame transaction without running its frames.

    Supply the state in the form of `state_root` and the gas used before this transaction.
    The check uses the default blob schedule of the fork.
    The result gives the sender, the price per gas and this transaction's blob gas.
    """
    return Included(
        *_native.tx_check_frame_in_block(
            fork,
            chain_id,
            tx,
            state,
            gas_limit,
            execution_gas_used,
            state_gas_used,
            blob_gas_used,
            base_fee,
            excess_blob_gas,
        )
    )


class Admitted(NamedTuple):
    """A transaction that a node keeps in its pool: its sender, and whether it may go whole."""

    sender: bytes
    may_broadcast_whole: bool


def admit_to_pool(fork: str, chain_id: int, tx: bytes, state: bytes) -> Admitted:
    """Check that a node may keep a transaction from a peer, against the accounts of a state."""
    return Admitted(*_native.tx_admit_to_pool(fork, chain_id, tx, state))


class Run(NamedTuple):
    """What one transaction leaves, with the accounts of the state after it."""

    state_root: bytes
    logs_hash: bytes
    gas_used: int
    # A frame transaction has no success, since each of its frames has a status.
    succeeded: bool | None
    # The receipt is its typed encoding, as a block holds it.
    receipt: bytes
    # Each account is its address, nonce, balance and code, then its storage slots with values.
    accounts: list[tuple[bytes, int, int, bytes, list[tuple[bytes, int]]]]


def run(fork: str, chain_id: int, tx: bytes, state: bytes, env: bytes) -> Run:
    """Run one transaction on a state in the form of `state_root`, in a block that `env` encodes."""
    return Run(*_native.tx_run(fork, chain_id, tx, state, env))


def trace_eip3155(fork: str, chain_id: int, tx: bytes, state: bytes, env: bytes) -> list[str]:
    """The trace of one transaction as the lines of EIP-3155, run as `run` runs it."""
    return _native.tx_trace_eip3155(fork, chain_id, tx, state, env)


def state_test(text: str, trace: bool) -> tuple[list[str], str, bool]:
    """Run each entry of a state test file: its EIP-3155 lines, its results, whether all pass."""
    return _native.state_test(text, trace)


def t8n(
    fork: str, chain_id: str, alloc: str, env: str, txs: str, reward: str
) -> tuple[str, str, str]:
    """Run a block body from the t8n files: result.json and alloc.json as texts, then the body."""
    return _native.t8n(fork, chain_id, alloc, env, txs, reward)


def settle(fork: str, tx: bytes, base_fee: int, gas_left: int, refund_counter: int) -> Settlement:
    """Settle the gas of a transaction, from its gas left and its refund counter."""
    return Settlement(*_native.tx_settle(fork, tx, base_fee, gas_left, refund_counter))


__all__ = [
    "Admitted",
    "Checked",
    "Included",
    "Run",
    "Settlement",
    "admit_to_pool",
    "check",
    "check_frame_in_block",
    "check_in_block",
    "elided_check",
    "intrinsic_gas",
    "network_check",
    "personal_digest",
    "recover_sender",
    "run",
    "settle",
    "state_test",
    "t8n",
    "trace_eip3155",
    "tx_hash",
    "tx_type",
    "TransactionError",
]
