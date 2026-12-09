"""A block whose frame transaction carries a leanSPHINCS proof, served by the JSON-RPC export."""

import json
import re
from functools import cache
from pathlib import Path
from typing import Final, NamedTuple

import pytest

import yaml_values
from ethlib.cryptography import keccak, leansphincs, secp256k1
from ethlib.errors import BlockError, RpcError
from ethlib.execution import blocks, fees, rpc, transactions
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from json_values import as_object, as_str
from raising import raises
from rlp_items import as_bytes, as_int, as_list

# The signature of the transaction's signature hash, by leanVM's signer.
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

# EIP-8141: the modes of the frames, the approval of execution and payment, and two verifiers.
VERIFY: Final = 1
PROOF: Final = 3
APPROVE_EXECUTION_AND_PAYMENT: Final = 3
SECP256K1_VERIFIER: Final = (0x81A1).to_bytes(20, "big")
LEANSPHINCS_VERIFIER: Final = (0x81A3).to_bytes(20, "big")

# The request contracts of Hegotá: EIP-7002, EIP-7251, and two each of EIP-8282 and EIP-8483.
# A block whose request contract has no code is invalid, so each holds STOP and returns no request.
REQUEST_CONTRACTS: Final = [
    "00000961ef480eb55e80d19ad83579a64c007002",
    "0000bbddc7ce488642fb579f8b00f3a590007251",
    "0000bff46984e3725691fa540a8c7589300d8282",
    "000064d678505ad48f8ccb093bc65613800e8282",
    "0000cb477fcdafce22307a89f990bff8f87795aa",
    "000018973c6addcd2abdde521f97bc7bc5f4b9a3",
]

# The positions of the header fields that the test sets, as `Blocks/Header.lean` orders them.
PARENT_HASH: Final = 0
NUMBER: Final = 8
GAS_LIMIT: Final = 9
TIMESTAMP: Final = 11
BASE_FEE: Final = 15
EXCESS_BLOB_GAS: Final = 18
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

CONFIG: Final = {
    "chainId": CHAIN_ID,
    "depositContractAddress": "0x" + "00" * 20,
    "activations": [["frontier", "block", 0], [FORK, "time", 0]],
    "blobSchedules": [["time", 0, 14, 21, 11684671]],
}


def _int(value: int) -> bytes:
    """The minimal big-endian bytes of an integer, as RLP takes it."""
    return value.to_bytes((value.bit_length() + 7) // 8, "big")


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


def _state() -> bytes:
    """The state of the genesis block: the funded sender, and the request contracts."""
    sender = [SENDER, b"", _int(10**18), b"", []]
    contracts = [[bytes.fromhex(a), b"", b"", b"\x00", []] for a in REQUEST_CONTRACTS]
    return rlp.encode([sender, *contracts])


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
    )


def _header(block: bytes) -> list[Item]:
    """The header of a block in RLP form."""
    return as_list(rlp.decode(block), 0)


def _proof_frame(verifier: bytes, key: bytes, proof: bytes, gas: int) -> list[Item]:
    """A proof frame whose zero message stands for the signature hash of its transaction."""
    return [_int(PROOF), b"", verifier, [_int(gas), b""], b"", key + bytes(32) + proof]


def _transaction(leansphincs_proof: bytes, secp256k1_proof: bytes) -> list[Item]:
    """The seven fields of the frame transaction, with its two proofs."""
    public_key = _case().public_key
    frames: list[Item] = [
        _proof_frame(LEANSPHINCS_VERIFIER, public_key, leansphincs_proof, 20_000),
        _proof_frame(SECP256K1_VERIFIER, bytes(12) + SENDER, secp256k1_proof, 10_000),
        # The default code approves when the transaction proves the sender's secp256k1 claim.
        [_int(VERIFY), _int(APPROVE_EXECUTION_AND_PAYMENT), b"", [_int(50_000), b""], b"", b""],
    ]
    return [_int(CHAIN_ID), [], b"", SENDER, frames, [_int(10**16), _int(1)], []]


def _signature_hash(fields: list[Item]) -> bytes:
    """EIP-8141, Signature Hash: the proof of each proof frame gives way to its length."""
    frames: list[Item] = []
    for frame in as_list(fields[4]):
        frame = list(as_list(frame))
        if frame[0] == _int(PROOF):
            data = as_bytes(frame[5])
            frame[5] = [data[:64], _int(len(data) - 64)]
        frames.append(frame)
    return keccak.keccak256(b"\x06" + rlp.encode([*fields[:4], frames, *fields[5:]]))


def _signed(leansphincs_proof: bytes) -> bytes:
    """The frame transaction with this leanSPHINCS proof, and the sender's secp256k1 proof."""
    # The signature hash holds the length of each proof, not its bytes.
    message = _signature_hash(_transaction(leansphincs_proof, bytes(65)))
    signature = secp256k1.sign(SENDER_KEY, message)
    # The secp256k1 verifier takes `v || r || s`, and the signer gives `r || s || v`.
    return b"\x06" + rlp.encode(_transaction(leansphincs_proof, signature[64:] + signature[:64]))


def _parent() -> list[tuple[str, bytes, list[bytes]]]:
    """The recent blocks of the chain before block 1: genesis."""
    return [(FORK, rlp.encode(_header(_genesis())), [])]


def _block(tx: bytes) -> bytes:
    """The block of the transaction after genesis, with the header fields that its run gives."""
    parent = _header(_genesis())
    header = list(parent)
    header[PARENT_HASH] = blocks.header_hash(FORK, rlp.encode(parent))
    header[NUMBER] = _int(1)
    header[TIMESTAMP] = _int(12)
    header[SLOT_NUMBER] = _int(1)
    header[PARENT_BEACON_BLOCK_ROOT] = b"\x01" * 32
    base_fee = as_int(parent[BASE_FEE])
    header[BASE_FEE] = _int(fees.calculate_base_fee_per_gas(as_int(parent[GAS_LIMIT]), 0, base_fee))
    header[EXCESS_BLOB_GAS] = _int(fees.calc_excess_blob_gas(FORK, 0, 0, base_fee))
    # Each run reports the first field of the header that disagrees with it.
    for _ in range(len(OUTPUT_FIELDS) + 1):
        block = rlp.encode([header, [tx], [], []])
        try:
            blocks.state_transition(CONFIG, _state(), _parent(), FORK, block)
        except BlockError as error:
            match = OUTPUT_ERROR.fullmatch(str(error))
            if match is None or match[1] not in OUTPUT_FIELDS:
                raise
            value = match[2]
            computed = bytes.fromhex(value[2:]) if value.startswith("0x") else _int(int(value))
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
    """The block of the transaction with the pinned signature as its proof."""
    return _block(_signed(_case().signature))


def _with_proof(block: bytes, proof: bytes) -> bytes:
    """The block with the leanSPHINCS proof replaced, and the header kept."""
    header, _, ommers, withdrawals = as_list(rlp.decode(block))
    return rlp.encode([header, [_signed(proof)], ommers, withdrawals])


def _request(method: str, params: list[object]) -> str:
    """The text of a JSON-RPC request."""
    return json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params})


def test_case_signs_the_signature_hash() -> None:
    public_key, message, signature = _case()
    # The proofs leave the signature hash, so a placeholder of the right length gives it.
    assert _signature_hash(_transaction(bytes(len(signature)), bytes(65))) == message
    assert leansphincs.verify(public_key, message, signature)


def test_block_with_the_proof_is_served() -> None:
    block = _valid_block()
    [answer] = _serve(block, [_request("eth_getBlockByNumber", ["latest", False])])
    assert answer is not None
    result = json.loads(answer)["result"]
    assert result["number"] == "0x1"
    assert result["hash"] == "0x" + blocks.header_hash(FORK, rlp.encode(_header(block))).hex()
    tx_hash = transactions.tx_hash(FORK, _signed(_case().signature))
    assert result["transactions"] == ["0x" + tx_hash.hex()]


# The first byte of the signature, one in its middle, and its last.
@pytest.mark.parametrize(
    "position", [0, leansphincs.SIGNATURE_LEN // 2, leansphincs.SIGNATURE_LEN - 1]
)
def test_flipped_proof_byte_is_rejected(position: int) -> None:
    proof = bytearray(_case().signature)
    proof[position] ^= 0x01
    # The signature hash leaves out the proof, so the secp256k1 claim of frame 1 still holds.
    # The transaction fails before the roots are compared, so the kept header is never checked.
    block = _with_proof(_valid_block(), bytes(proof))
    message = (
        "block 1: transaction 0 rejected: frameExecution "
        "(EthLib.Execution.FrameTransactions.FrameInvalidity.claimFailed 0)"
    )
    with raises(RpcError, message) as error:
        _serve(block, [_request("eth_blockNumber", [])])
    assert error.value.code == INVALID_TRANSACTION
