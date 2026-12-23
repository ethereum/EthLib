"""JSON-RPC answers for blocks with proof frames, including a signed leanSPHINCS claim."""

import json
import re
from functools import cache
from pathlib import Path
from typing import Final, NamedTuple

import pytest

import json_values
import yaml_values
from ethlib import JsonValue
from ethlib.cryptography import leansphincs, secp256k1
from ethlib.cryptography.keccak import keccak256
from ethlib.errors import BlockError, RpcError
from ethlib.execution import blocks, fees, rpc, transactions
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from frame_transactions import (
    APPROVE_EXECUTION,
    APPROVE_EXECUTION_AND_PAYMENT,
    APPROVE_PAYMENT,
    LEANSPHINCS_VERIFIER,
    SECP256K1_VERIFIER,
    Mode,
    claim,
    frame,
    int_bytes,
    signature_hash,
    signature_hash_40,
)
from json_values import as_object, as_str
from raising import raises
from rlp_items import as_bytes, as_int, as_list

from .chain import FIXTURES, read_fixture, replay_chain, with_detail

# The signature of the 40-byte signature hash, by lean-sphincs's Python reference.
# `tests/sources.toml` and `SHA256SUMS` pin it, and `format.md` beside it says how it was made.
SIGNATURE_CASE: Final = (
    Path(__file__).resolve().parents[4]
    / "tests/cryptography/leansphincs/sign/sign_frame_signature_hash/data.yaml"
)

FORK: Final = "hegota"
CHAIN_ID: Final = 1337

# The sender approves with a secp256k1 key, which the default code of a VERIFY frame checks.
SENDER_KEY: Final = bytes(31) + b"\x01"
SENDER: Final = secp256k1.address(SENDER_KEY)
OTHER_KEY: Final = bytes(31) + b"\x02"
# The type 2 call and each of the two DEFAULT frames call a different contract.
LOGGER: Final = b"\x22" * 20
FRAME_LOGGERS: Final = (b"\x33" * 20, b"\x44" * 20)


# The request contracts of Hegotá: EIP-7002, EIP-7251, and two each of EIP-8282 and EIP-8483.
# A block whose request contract has no code is invalid, so each holds STOP and returns no request.
REQUEST_CONTRACTS: Final = [
    "00000961ef480eb55e80d19ad83579a64c007002",
    "0000bbddc7ce488642fb579f8b00f3a590007251",
    "0000bff46984e3725691fa540a8c7589300d8282",
    "000064d678505ad48f8ccb093bc65613800e8282",
    "8874c93c00294137fc7f76089058d1cdf40a8483",
    "b02e5e352e1abbd14ebb6968110cac90270b8483",
]

# The positions of the header fields that the test sets, as `Blocks/Header.lean` orders them.
PARENT_HASH: Final = 0
NUMBER: Final = 8
GAS_LIMIT: Final = 9
TIMESTAMP: Final = 11
BASE_FEE: Final = 15
PARENT_BEACON_BLOCK_ROOT: Final = 19
SLOT_NUMBER: Final = 22

# The header fields that the run of the body gives, by the block error that reports each.
# The error gives the value in the header, then the value that the run computed.
# No export builds a block at Hegotá, so the run is its own oracle for these fields.
# This test checks that the block with the proof is accepted, not its roots.
OUTPUT_FIELDS: Final = {
    "wrongGasUsed": 10,
    "wrongTransactionsRoot": 4,
    "wrongStateRoot": 3,
    "wrongReceiptRoot": 5,
    "wrongBloom": 6,
    "wrongWithdrawalsRoot": 16,
    "wrongBlobGasUsed": 17,
    "wrongRequestsHash": 20,
    "wrongBlockAccessListHash": 21,
}
OUTPUT_ERROR: Final = re.compile(
    r"block invalid: (\w+) \(expected := [^)]*\) \(actual := (?:some )?(0x[0-9a-f]*|[0-9]+)\)"
)

# The code of `BlockError.invalidTransaction` (`EthLib/Execution/Blocks/Validate.lean`).
INVALID_TRANSACTION: Final = 224

# Use a different update fraction from the fork default to test the chain's blob price.
BLOB_UPDATE_FRACTION: Final = 2**21
CONFIG: Final = {
    "chainId": CHAIN_ID,
    "depositContractAddress": "0x" + "00" * 20,
    "activations": [["frontier", "block", 0], [FORK, "time", 0]],
    "blobSchedules": [["time", 0, 14, 21, BLOB_UPDATE_FRACTION]],
}


class Case(NamedTuple):
    """The pinned leanSPHINCS signature: its public key, its message and its bytes."""

    public_key: bytes
    message: bytes
    signature: bytes


def _hex(text: str) -> bytes:
    assert text.startswith("0x"), text
    return bytes.fromhex(text[2:])


@cache
def _case() -> Case:
    """The pinned case."""
    case = as_object(yaml_values.load(SIGNATURE_CASE))
    return Case(
        public_key=_hex(as_str(case, "output", "public_key")),
        message=_hex(as_str(case, "input", "message")),
        signature=_hex(as_str(case, "output", "signature")),
    )


def _proof() -> bytes:
    """The leanSPHINCS proof of the pinned case: its signature."""
    return _case().signature


def _claim_key() -> bytes:
    """The key of the leanSPHINCS claim: the 40-byte public key."""
    return _case().public_key


def _state() -> bytes:
    """The state of the genesis block: funded senders, loggers and request contracts."""
    sender = [SENDER, b"", int_bytes(10**18), b"", []]
    contracts = [[bytes.fromhex(a), b"", b"", b"\x00", []] for a in REQUEST_CONTRACTS]
    other = [secp256k1.address(OTHER_KEY), b"", int_bytes(10**18), b"", []]
    # PUSH0 PUSH0 LOG0 STOP emits one empty log.
    loggers = [[a, b"", b"", bytes.fromhex("5f5fa000"), []] for a in (LOGGER, *FRAME_LOGGERS)]
    return rlp.encode([sender, other, *loggers, *contracts])


@cache
def _genesis() -> bytes:
    return blocks.genesis_block(
        FORK,
        _state(),
        coinbase=bytes(20),
        difficulty=0,
        gas_limit=60_000_000,
        timestamp=0,
        extra_data=b"",
        mix_hash=bytes(32),
        nonce=bytes(8),
        # An excess equal to the update fraction gives a blob base fee of floor(e) = 2 wei.
        excess_blob_gas=BLOB_UPDATE_FRACTION,
    )


def _header(block: bytes) -> list[Item]:
    """The header of a block in RLP form."""
    return as_list(rlp.decode(block), 0)


def _proof_frame(
    verifier: bytes, key: bytes, proof: bytes, gas: int, message: bytes = bytes(32)
) -> list[Item]:
    """A proof frame whose zero message stands for the signature hash of its transaction."""
    return frame(Mode.PROOF, execution=gas, target=verifier, data=claim(key, message) + proof)


def _transaction(
    proofs: list[Item],
    calls: list[Item],
    secp256k1_proof: bytes,
    fee_fields: tuple[int, int],
    blob_hashes: tuple[bytes, ...],
    nonce: int = 0,
    scope: int = APPROVE_EXECUTION_AND_PAYMENT,
) -> list[Item]:
    """The proof frames, the sender's approval and the calls it authorizes."""
    frames: list[Item] = [
        *proofs,
        _proof_frame(SECP256K1_VERIFIER, bytes(12) + SENDER, secp256k1_proof, 10_000),
        frame(Mode.VERIFY, execution=50_000, flags=scope),
        *calls,
    ]
    max_fee, tip = fee_fields
    return [
        int_bytes(CHAIN_ID),
        [],
        int_bytes(nonce),
        SENDER,
        frames,
        [int_bytes(max_fee), int_bytes(tip)],
        list(blob_hashes),
    ]


def _signed_frames(
    proofs: list[Item],
    calls: list[Item],
    *,
    fee_fields: tuple[int, int] = (10**16, 1),
    blob_hashes: tuple[bytes, ...] = (),
    nonce: int = 0,
    scope: int = APPROVE_EXECUTION_AND_PAYMENT,
) -> bytes:
    def payload(proof: bytes) -> list[Item]:
        return _transaction(proofs, calls, proof, fee_fields, blob_hashes, nonce, scope)

    # The signature hash holds the length of each proof, not its bytes.
    message = signature_hash(payload(bytes(65)))
    signature = secp256k1.sign(SENDER_KEY, message)
    # The secp256k1 verifier takes v || r || s, and the signer gives r || s || v.
    proof = signature[64:] + signature[:64]
    return b"\x06" + rlp.encode(payload(proof))


def _leansphincs_frame(key: bytes, proof: bytes, message: bytes = bytes(40)) -> list[Item]:
    """A leanSPHINCS proof frame, whose 40 zero bytes stand for the 40-byte signature hash."""
    # EIP-8141, Protocol Verifiers, at 4cebdca7c381465dfe83f761be46786e8c63489c.
    # The verifier takes a 40-byte key and message and charges 23500 gas after address access.
    return _proof_frame(LEANSPHINCS_VERIFIER, key, proof, 30_000, message)


def _signed(key: bytes, leansphincs_proof: bytes, message: bytes = bytes(40)) -> bytes:
    return _signed_frames([_leansphincs_frame(key, leansphincs_proof, message)], [])


def _ordinary_call(*, nonce: int = 0) -> bytes:
    """A type 2 call from a different sender so either transaction can go first."""
    fields: list[Item] = [
        int_bytes(CHAIN_ID),
        int_bytes(nonce),
        b"\x03",
        int_bytes(2_000_000_000),
        int_bytes(100_000),
        LOGGER,
        b"",
        b"",
        [],
    ]
    signature = secp256k1.sign(OTHER_KEY, keccak256(b"\x02" + rlp.encode(fields)))
    r, s, v = signature[:32], signature[32:64], signature[64]
    return b"\x02" + rlp.encode([*fields, int_bytes(v), r.lstrip(b"\0"), s.lstrip(b"\0")])


def _parent() -> list[tuple[str, bytes, list[bytes]]]:
    """The recent blocks of the chain before block 1: genesis."""
    return [(FORK, rlp.encode(_header(_genesis())), [])]


def _first_header() -> list[Item]:
    """The header of block 1, without the fields that the run of its body gives."""
    parent = _header(_genesis())
    # EIP-7918 keeps the excess unchanged because the reserve binds and genesis used no blobs.
    header = list(parent)
    header[PARENT_HASH] = blocks.header_hash(FORK, rlp.encode(parent))
    header[NUMBER] = int_bytes(1)
    header[TIMESTAMP] = int_bytes(12)
    header[SLOT_NUMBER] = int_bytes(1)
    header[PARENT_BEACON_BLOCK_ROOT] = b"\x01" * 32
    base_fee = as_int(parent[BASE_FEE])
    header[BASE_FEE] = int_bytes(
        fees.calculate_base_fee_per_gas(as_int(parent[GAS_LIMIT]), 0, base_fee)
    )
    return header


def _block(*txs: bytes) -> bytes:
    """Block 1 with the header fields that its execution gives."""
    header = _first_header()
    # Each run reports the first field of the header that disagrees with it.
    for _ in range(len(OUTPUT_FIELDS) + 1):
        block = rlp.encode([header, list(txs), [], []])
        try:
            blocks.state_transition(CONFIG, _state(), _parent(), FORK, block)
        except BlockError as error:
            match = OUTPUT_ERROR.fullmatch(str(error))
            if match is None or match[1] not in OUTPUT_FIELDS:
                raise
            value = match[2]
            computed = bytes.fromhex(value[2:]) if value.startswith("0x") else int_bytes(int(value))
            header[OUTPUT_FIELDS[match[1]]] = computed
        else:
            return block
    raise AssertionError("each field was set, and the run still disagrees")


def _serve(block: bytes, requests: list[str]) -> list[str | None]:
    """The answers of the chain of genesis and the block, with the block as its head."""
    head = blocks.header_hash(FORK, rlp.encode(_header(block)))
    chain = [(FORK, _genesis()), (FORK, block)]
    return rpc.serve(CONFIG, _state(), chain, (head, bytes(32), bytes(32)), CHAIN_ID, requests)


@cache
def _valid_block() -> bytes:
    """The block of the transaction with the pinned public key and signature as its proof."""
    return _block(_signed(_claim_key(), _proof()))


def _request(method: str, params: list[object]) -> str:
    """The text of a JSON-RPC request."""
    return json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})


def test_case_signs_the_signature_hash() -> None:
    # The proofs leave the signature hash, so a placeholder of the right length gives it.
    proof_frame = _leansphincs_frame(_claim_key(), bytes(len(_proof())))
    sig_hash = signature_hash_40(_transaction([proof_frame], [], bytes(65), (10**16, 1), ()))
    # The verifier checks a signature of the 40-byte message of the claim, with no padding.
    assert _case().message == sig_hash


def test_case_signature_verifies() -> None:
    public_key, message, signature = _case()
    assert leansphincs.verify(public_key, message, signature)


def test_block_with_the_proof_is_served() -> None:
    block = _valid_block()
    [answer] = _serve(block, [_request("eth_getBlockByNumber", ["latest", False])])
    assert answer is not None
    result = as_object(json_values.parse(answer), "result")
    assert result["number"] == "0x1"
    assert result["hash"] == "0x" + blocks.header_hash(FORK, rlp.encode(_header(block))).hex()
    tx_hash = transactions.tx_hash(FORK, _signed(_claim_key(), _proof()))
    assert tx_hash == _case().message[:32]
    assert result["transactions"] == ["0x" + tx_hash.hex()]


def test_raw_lookup_by_signature_hash_returns_the_proofs() -> None:
    raw = _signed(_claim_key(), _proof())
    tx_hash = _case().message[:32]
    by_id, by_payload = _serve(
        _valid_block(),
        [_request("debug_getRawTransaction", ["0x" + h.hex()]) for h in [tx_hash, keccak256(raw)]],
    )
    assert by_id is not None and by_payload is not None
    assert as_str(json_values.parse(by_id), "result") == "0x" + raw.hex()
    assert as_object(json_values.parse(by_payload), "error") == {
        "code": -32001,
        "message": "Resource not found: unknown transaction",
    }


def test_transaction_root_keeps_the_proof_bytes() -> None:
    raw = _signed(_claim_key(), _proof())
    changed = _signed(_claim_key(), bytes(len(_proof())))
    assert transactions.tx_hash(FORK, raw) == transactions.tx_hash(FORK, changed)
    block = _valid_block()
    other = rlp.encode([_header(block), [changed], [], []])
    assert blocks.transactions_root(FORK, block) != blocks.transactions_root(FORK, other)


def test_validated_block_includes_system_calls_at_a_low_gas_limit() -> None:
    """At Hegotá, even an empty block touches the six request contracts."""
    # EIP-8483 gives a fixed allowance even when every contract returns no requests.
    # At Glamsterdam this gas limit permits no item: test_simulate.test_item_cap_with_validation.
    overrides = {"gasLimit": hex(1004)}
    payload = {"blockStateCalls": [{"blockOverrides": overrides}], "validation": True}
    [answer] = _serve(_block(), [_request("eth_simulateV1", [payload])])
    assert answer is not None
    result = as_object(json_values.parse(answer), "result", 0)
    assert result["gasLimit"] == hex(1004)
    assert result["blockAccessListHash"] != "0x" + blocks.block_access_list_hash(b"\xc0").hex()


# The rewards follow eth_feeHistory in src/eth/fee_market.yaml at the pin in Rpc/Fees.lean.
# The frame fees follow EIP-8141, Fee budget and Transaction settlement.
# Repository: ethereum/EIPs
# Commit: 2a8d5a46622e01fe04eb602965c33fdd1cc6d57f
def test_fee_history_of_a_frame_transaction() -> None:
    """An empty block gives zeroes, then the frame transaction pays the full 1 wei per gas."""
    request = _request("eth_feeHistory", ["0x2", "latest", [0, 50, 100]])
    [reply] = _serve(_valid_block(), [request])
    assert reply is not None
    assert json_values.as_list(json_values.parse(reply), "result", "reward") == [
        ["0x0", "0x0", "0x0"],
        ["0x1", "0x1", "0x1"],
    ]


@pytest.mark.parametrize("ordinary_index", [0, 1])
def test_fee_history_of_a_capped_frame_transaction(ordinary_index: int) -> None:
    """The frame tip uses the gas charged at settlement and excludes the blob fee."""
    # EIP-8141, Gas Accounting. The claim has 44 zero and 22 nonzero bytes.
    # All 65 bytes of the proof count as nonzero.
    # EIP-8141 sets the base at 9000 gas and the proof floor rate at 48 gas per byte.
    # The other floor rate, 64 gas per byte, is the EIP-7976 rate that EIP-8141 lists.
    # Repository: ethereum/EIPs
    # Commit: 9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1
    intrinsic = 9_000 + 2 * 475 + 4 * (44 + 4 * (22 + 65))
    max_gas = intrinsic + 10_000 + 50_000
    # The proof costs its limit and VERIFY pays only the warm access to the sender.
    # Both totals exceed the calldata floor of 9000 + 64 * (164 + 11 - 65) + 48 * 65 gas.
    used = intrinsic + 10_000 + 100
    # EIP-1559 sets the base fee one eighth below that of genesis, which used no gas.
    base_fee = 875_000_000
    # EIP-4844 gives fake_exponential(1, 2**21, 2**21) = 2 wei per blob gas.
    # The fork's default update fraction would give 1.
    blob_fee = 2 * 2**17
    # The budget covers the base fees at maximum gas exactly, so GASPRICE gives only the base fee.
    budget = max_gas * base_fee + blob_fee
    bid = 2_100_000_000
    framed = _signed_frames([], [], fee_fields=(budget, bid), blob_hashes=(b"\x01" + bytes(31),))
    txs = [framed]
    txs.insert(ordinary_index, _ordinary_call())
    # At settlement the unused gas frees part of the budget for the tip.
    paid = budget - used * base_fee - blob_fee
    assert 0 < paid < used * bid
    # EthLib rounds the settled tip down to whole wei per gas.
    reward, remainder = divmod(paid, used)
    assert (reward, remainder) == (2_019_728_929, 12_878)
    beneficiary = "0x" + "00" * 20
    balance, history = _serve(
        _block(*txs),
        [
            _request("eth_getBalance", [beneficiary, "latest"]),
            _request("eth_feeHistory", ["0x1", "latest", [0, 41, 42, 50, 100]]),
        ],
    )
    assert balance is not None and history is not None
    # The type 2 call pays 3 wei per gas on 15000 gas (EIP-2780), two PUSH0s and LOG0.
    # Its 15379 gas covers between 41 and 42 percent of the 36997 gas of the two receipts.
    assert int(as_str(json_values.parse(balance), "result"), 16) == paid + 3 * (15_000 + 4 + 375)
    result = as_object(json_values.parse(history), "result")
    assert json_values.as_list(result, "baseFeePerBlobGas")[0] == "0x2"
    assert json_values.as_list(result, "reward") == [
        ["0x3", "0x3", hex(reward), hex(reward), hex(reward)]
    ]


def _frame_hash(tx: bytes) -> str:
    """EIP-8141, Transaction Hash: the canonical signature hash of a frame transaction."""
    fields = as_list(rlp.decode(tx[1:]))
    return "0x" + signature_hash(fields).hex()


def _submit(raw: bytes, *, head: bytes | None = None) -> dict[str, JsonValue]:
    """Submit against the state after an empty block unless the test supplies another head."""
    request = _request("eth_sendRawTransaction", ["0x" + raw.hex()])
    (response,) = _serve(_block() if head is None else head, [request])
    assert response is not None
    return as_object(json_values.parse(response))


# EIP-8141, Transaction Hash, Behavior, Default code and Networking.
# Repository: ethereum/EIPs
# Commit: 255a0b123e449404e1fa8c732cd14a5afda3ca2b
def test_submit_frame_before_hegota() -> None:
    """The chain of the execution-apis fixtures predates type 6."""
    raw = _signed(_claim_key(), _proof())
    request = _request("eth_sendRawTransaction", ["0x" + raw.hex()])
    (response,) = replay_chain().serve([request])
    assert response is not None
    assert as_object(json_values.parse(response), "error") == with_detail(
        {"code": -32000, "message": "Invalid input"},
        "transaction type 6 does not exist at the fork",
    )


def test_submit_frame_signature_hash() -> None:
    """The identifier is the first 32 bytes of the message signed with leanSPHINCS."""
    raw = _signed(_claim_key(), _proof())
    expected = "0x" + _case().message[:32].hex()
    assert _submit(raw) == {"jsonrpc": "2.0", "id": 1, "result": expected}


def test_submit_frame_wrong_chain() -> None:
    """The chain check precedes the proof check, which the changed payload would also fail."""
    fields = as_list(rlp.decode(_signed_frames([], [])[1:]))
    fields[0] = int_bytes(1)
    assert _submit(b"\x06" + rlp.encode(fields))["error"] == with_detail(
        {"code": -32003, "message": "Transaction rejected"}, f"chain ID 1, not {CHAIN_ID}"
    )


def test_submit_frame_invalid_proof() -> None:
    """A proof of the right length preserves the identifier even when verification fails."""
    raw = _signed(_claim_key(), bytes(len(_proof())))
    assert _frame_hash(raw) == "0x" + _case().message[:32].hex()
    assert _submit(raw)["error"] == with_detail(
        {"code": -32003, "message": "Transaction rejected"},
        "the frame transaction is invalid once its frames run",
    )


def test_submit_frame_without_payer() -> None:
    """The sender approves execution alone, so no frame approves payment."""
    raw = _signed_frames([], [], scope=APPROVE_EXECUTION)
    assert _submit(raw)["error"] == with_detail(
        {"code": -32003, "message": "Transaction rejected"},
        "the frame transaction is invalid once its frames run",
    )


def test_submit_frame_separate_approvals() -> None:
    """Local submission allows the sender to approve execution and payment in separate frames."""
    # EIP-8141 restricts the public mempool to a single approval.
    payment = frame(Mode.VERIFY, execution=10_000, flags=APPROVE_PAYMENT)
    raw = _signed_frames([], [payment], scope=APPROVE_EXECUTION)
    assert _submit(raw)["result"] == _frame_hash(raw)


def test_submit_frame_failed_call_after_approval() -> None:
    """A DEFAULT frame can run out of gas after approval and leave the transaction valid."""
    # Even a warm access to the target costs more than one gas.
    call = frame(Mode.DEFAULT, execution=1, target=LOGGER)
    raw = _signed_frames([], [call])
    assert _submit(raw)["result"] == _frame_hash(raw)


def test_submit_frame_nonce_too_low() -> None:
    """The head contains this transaction, so the sender has spent nonce zero."""
    raw = _signed(_claim_key(), _proof())
    assert json_values.as_int(_submit(raw, head=_valid_block()), "error", "code") == 1


def test_submit_future_nonce() -> None:
    """EthLib accepts a future nonce for type 2 and requires an exact match for type 6."""
    ordinary = _ordinary_call(nonce=1)
    assert _submit(ordinary)["result"] == "0x" + keccak256(ordinary).hex()
    raw = _signed_frames([], [], nonce=1)
    assert json_values.as_int(_submit(raw), "error", "code") == 2


def test_submit_frame_with_blob() -> None:
    """The network form carries the sidecar, which contributes no bytes to the identifier."""
    (exchange,) = read_fixture(FIXTURES / "eth_sendRawTransaction/send-blob-tx.io").exchanges
    blob_tx = _hex(as_str(json_values.parse(exchange.request), "params", 0))
    body, version, blobs, commitments, proofs = as_list(rlp.decode(blob_tx[1:]))
    raw = _signed_frames([], [], blob_hashes=(as_bytes(body, 10, 0),))
    payload = rlp.decode(raw[1:])
    assert _submit(raw)["error"] == with_detail(
        {"code": -32000, "message": "Invalid input"},
        "a frame transaction with blobs comes without its sidecar",
    )
    short = b"\x06" + rlp.encode([payload, version, blobs, commitments, as_list(proofs)[:-1]])
    assert _submit(short)["error"] == with_detail(
        {"code": -32000, "message": "Invalid input"},
        "the counts of blobs, commitments and proofs do not match",
    )
    wrapped = b"\x06" + rlp.encode([payload, version, blobs, commitments, proofs])
    assert _submit(wrapped)["result"] == _frame_hash(raw)


@pytest.mark.parametrize("ordinary_index", [0, 1])
def test_receipt_and_logs_in_a_mixed_block(ordinary_index: int) -> None:
    ordinary = _ordinary_call()
    calls: list[Item] = [frame(Mode.DEFAULT, execution=50_000, target=a) for a in FRAME_LOGGERS]
    framed = _signed_frames([], calls)
    txs = [framed]
    txs.insert(ordinary_index, ordinary)
    block = _block(*txs)
    ordinary_hash = "0x" + keccak256(ordinary).hex()
    frame_hash = _frame_hash(framed)
    address = "0x" + LOGGER.hex()
    replies = _serve(
        block,
        [
            _request("eth_getTransactionReceipt", [ordinary_hash]),
            _request("eth_getLogs", [{}]),
            _request("eth_getLogs", [{"address": address}]),
            _request("eth_getLogs", [{"address": "0x" + FRAME_LOGGERS[1].hex()}]),
            _request("eth_getLogs", [{"address": "0x" + SENDER.hex()}]),
            _request("eth_getTransactionReceipt", ["0x" + "00" * 32]),
            _request("eth_getTransactionReceipt", [frame_hash]),
            _request("eth_getBlockReceipts", ["latest"]),
        ],
    )
    receipt, all_logs, selected, second, empty, unknown, direct, whole = [
        as_object(json_values.parse(reply)) for reply in replies if reply is not None
    ]
    info = as_object(receipt, "result")
    assert info["transactionHash"] == ordinary_hash
    assert info["transactionIndex"] == hex(ordinary_index)
    assert info["status"] == "0x1"
    # EIP-2780 charges 15000 for the call. The two PUSH0s cost 4 and LOG0 costs 375.
    log_gas = 4 + 375
    ordinary_gas = 15_000 + log_gas
    # EIP-8141, Gas Accounting. The claim has 44 zero and 22 nonzero bytes.
    # All 65 bytes of the proof count as nonzero, and the base is 9000 gas as above.
    intrinsic = 9_000 + 4 * 475 + 4 * (44 + 4 * (22 + 65))
    # The proof costs its limit, VERIFY accesses the warm sender and both calls are cold.
    frame_gas = intrinsic + 10_000 + 100 + 2 * (3_000 + log_gas)
    cumulative = ordinary_gas + (frame_gas if ordinary_index else 0)
    assert int(as_str(info, "gasUsed"), 16) == ordinary_gas
    assert int(as_str(info, "cumulativeGasUsed"), 16) == cumulative

    # EIP-8141 counts each frame's logs in order, even when the filter drops them.
    expected = [("0x" + a.hex(), frame_hash, hex(1 - ordinary_index)) for a in FRAME_LOGGERS]
    expected.insert(2 * ordinary_index, (address, ordinary_hash, hex(ordinary_index)))
    logs = [as_object(log) for log in json_values.as_list(all_logs, "result")]
    assert [
        (log["address"], log["transactionHash"], log["transactionIndex"]) for log in logs
    ] == expected
    assert [log["logIndex"] for log in logs] == ["0x0", "0x1", "0x2"]
    assert selected["result"] == info["logs"] == [logs[2 * ordinary_index]]
    assert second["result"] == [logs[2 - ordinary_index]]
    assert empty["result"] == []
    assert unknown["result"] is None
    # A frame receipt has no single status. Its own JSON object remains unsupported.
    assert (
        direct["error"]
        == whole["error"]
        == {
            "code": -32603,
            "message": "Internal error: receipt: a frame receipt has no status",
        }
    )


def _assert_claim_fails(key: bytes, proof: bytes, claimed: bytes = bytes(40)) -> None:
    """A block whose transaction carries this leanSPHINCS claim is rejected on that claim."""
    # The signature hash leaves out the proof, so the secp256k1 claim of frame 1 still holds.
    # The transaction fails before the roots are compared, so the header leaves them unset.
    block = rlp.encode([_first_header(), [_signed(key, proof, claimed)], [], []])
    message = (
        "block 1: transaction 0 rejected: frameExecution "
        "(EthLib.Execution.FrameTransactions.FrameInvalidity.claimFailed 0)"
    )
    with raises(RpcError, message) as error:
        _serve(block, [_request("eth_blockNumber", [])])
    assert error.value.code == INVALID_TRANSACTION


# The first byte of the signature, one in its middle, and its last.
@pytest.mark.parametrize(
    "position", [0, leansphincs.SIGNATURE_LEN // 2, leansphincs.SIGNATURE_LEN - 1]
)
def test_flipped_signature_byte_is_rejected(position: int) -> None:
    proof = bytearray(_proof())
    proof[position] ^= 0x01
    _assert_claim_fails(_claim_key(), bytes(proof))


# The first byte of PK.seed, and the first byte of PK.root.
@pytest.mark.parametrize("position", [0, leansphincs.PUBLIC_KEY_LEN // 2])
def test_other_public_key_is_rejected(position: int) -> None:
    # The key of the claim is the public key, so a signature under another key fails.
    public_key = bytearray(_claim_key())
    public_key[position] ^= 0x01
    _assert_claim_fails(bytes(public_key), _proof())


# A proof one byte short, and one byte long.
@pytest.mark.parametrize("change", [-1, 1])
def test_proof_of_another_length_is_rejected(change: int) -> None:
    # The proof is exactly the 6772-byte signature.
    proof = _proof()[:-1] if change < 0 else _proof() + bytes(1)
    _assert_claim_fails(_claim_key(), proof)


def test_32_byte_message_is_rejected() -> None:
    # The verifier takes only 40-byte messages, so a zero 32-byte message fails with any proof.
    _assert_claim_fails(_claim_key(), _proof(), bytes(32))
