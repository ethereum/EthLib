"""The contracts of EIP-8483 at genesis, against sys-asm at 38c6ece and genesis-generator#359."""

from hashlib import sha256
from typing import Final

import pytest

import archives
from ethlib.cryptography.keccak import keccak256
from ethlib.execution import blocks, transactions
from ethlib.serialization import rlp
from ethlib.state import state_root
from frame_transactions import int_bytes
from json_values import as_int, as_object, as_str, load
from raising import raises
from rlp_items import as_bytes, as_list
from transactions.hegota import FUNDED_SENDER, account_of, run
from transactions.test_amsterdam import SENDER, _fee_market

# The runtime code and the signed proof of possession, pinned in tests/sources.toml.
_PINNED: Final = archives.REPO / "tests" / "execution" / "pq_registration"


def _code(path: str) -> bytes:
    """The runtime code in a pinned hex file."""
    return bytes.fromhex((_PINNED / path).read_text().strip())


# The address of each contract, from the EIP-7997 salts of sys-asm, with its runtime code.
VERIFIER: Final = bytes.fromhex("0435cdb9d078c10dd7bf49838f916c1a260c8483")
VALIDATOR: Final = bytes.fromhex("8874c93c00294137fc7f76089058d1cdf40a8483")
BUILDER: Final = bytes.fromhex("b02e5e352e1abbd14ebb6968110cac90270b8483")
CODES: Final = {
    VERIFIER: _code("lean-xmss/leanxmss.hex"),
    VALIDATOR: _code("pq_validator_registrations/main.hex"),
    BUILDER: _code("pq_builder_registrations/main.hex"),
}

# EIP-8483, Constants: the fixed fee of 0.0005 ETH and the queue slots of the contracts.
FEE: Final = 500_000_000_000_000
INHIBITOR_SLOT: Final = 0
QUEUE_TAIL_SLOT: Final = 3
QUEUE_OFFSET: Final = 4

# A leanXMSS signature at leaf 0x04030201 over the proof of possession of these keys.
_POP: Final = load(_PINNED / "proof_of_possession.json")
CHAIN_ID: Final = as_int(_POP, "chain_id")
BLS: Final = bytes.fromhex(as_str(_POP, "bls_pubkey"))
XMSS: Final = bytes.fromhex(as_str(_POP, "xmss_pubkey"))
EXTRA: Final = bytes.fromhex(as_str(_POP, "extra_pq_data"))
SWEEP: Final = bytes.fromhex(as_str(_POP, "sweep_threshold"))
SIGNATURE: Final = bytes.fromhex(as_str(_POP, "signature"))
MESSAGES: Final = as_object(load(_PINNED / "registration_messages.json"))

# EIP-8483: a validator registration of 2394 bytes and a builder registration of 2352 bytes.
VALIDATOR_REQUEST: Final = BLS + XMSS + EXTRA + SWEEP + SIGNATURE
BUILDER_REQUEST: Final = BLS + XMSS + SIGNATURE
# A consolidation: a BLS key, then 32 zero bytes and the BLS key of the target, 128 bytes.
CONSOLIDATION: Final = BLS + bytes(32) + b"\x77" * 48


def test_registration_messages() -> None:
    """Pin each signed field against the Keccak-256 answers from Foundry."""
    sums = (_PINNED / "SHA256SUMS").read_text().splitlines()
    for name in ("proof_of_possession.json", "registration_messages.json"):
        assert f"{sha256((_PINNED / name).read_bytes()).hexdigest()}  {name}" in sums

    cases = {
        "chain_31337": (CHAIN_ID, BLS, XMSS),
        "chain_0": (0, BLS, XMSS),
        "chain_1": (1, BLS, XMSS),
        # A chain ID truncated to 64 bits would give the message of chain 31337.
        "chain_high_bit": (2**255 + CHAIN_ID, BLS, XMSS),
        "chain_max": (2**256 - 1, BLS, XMSS),
        # Flip one bit in the BLS key, the public parameter and the Merkle root in turn.
        "bls": (CHAIN_ID, BLS[:-1] + bytes([BLS[-1] ^ 1]), XMSS),
        "parameter": (CHAIN_ID, BLS, bytes([XMSS[0] ^ 1]) + XMSS[1:]),
        "root": (CHAIN_ID, BLS, XMSS[:-1] + bytes([XMSS[-1] ^ 1])),
    }
    assert MESSAGES.keys() == cases.keys()
    for name, (chain_id, bls, xmss) in cases.items():
        message = blocks.xmss_registration_message(chain_id, bls, xmss)
        assert message == bytes.fromhex(as_str(MESSAGES, name)), name
        assert len(message) == 40 and message[32:] == bytes(8)


def test_registration_message_rejects_chain_ids_outside_one_word() -> None:
    with raises(ValueError, "cannot pass a negative int to Lean"):
        blocks.xmss_registration_message(-1, BLS, XMSS)
    bound = 2**256
    with raises(blocks.BlockError, f"expected an int below {bound}, got {bound}") as error:
        blocks.xmss_registration_message(bound, BLS, XMSS)
    assert error.value.code == 0


def test_registration_message_requires_exact_key_lengths() -> None:
    for bls in (BLS[:-1], BLS + b"\x00"):
        with raises(blocks.BlockError, f"expected 48 bytes, got {len(bls)}") as error:
            blocks.xmss_registration_message(CHAIN_ID, bls, XMSS)
        assert error.value.code == 0
    # Passing all 80 bytes of validator PQ data would also bind the unsigned half.
    for xmss in (XMSS[:-1], XMSS + b"\x00", XMSS + EXTRA):
        with raises(blocks.BlockError, f"expected 40 bytes, got {len(xmss)}") as error:
            blocks.xmss_registration_message(CHAIN_ID, BLS, xmss)
        assert error.value.code == 0


def _accounts() -> dict[bytes, list[rlp.Item]]:
    """The accounts that the export gives, by address."""
    entries = [as_list(entry) for entry in as_list(rlp.decode(blocks.pq_registration_predeploys()))]
    return {as_bytes(entry[0]): entry for entry in entries}


def test_the_export_holds_the_three_contracts_with_the_code_of_sys_asm() -> None:
    accounts = _accounts()
    assert sorted(accounts) == sorted(CODES)
    for address, code in CODES.items():
        _, nonce, balance, installed, storage = accounts[address]
        assert as_bytes(installed) == code
        # The genesis generator gives each contract nonce 1 and no ether.
        assert rlp.decode_as("nat", rlp.encode(nonce)) == 1
        assert rlp.decode_as("u256", rlp.encode(balance)) == 0
        # The constructors write no storage, so the inhibitor slot reads 0: the queue is open.
        assert as_list(storage) == []


def test_the_verifier_has_the_code_hash_of_sys_asm() -> None:
    # sys-asm, test/PQRegistration.t.sol: leanxmss_runtime_codehash, the 908-byte verifier.
    code = as_bytes(_accounts()[VERIFIER][3])
    assert len(code) == 908
    assert (
        keccak256(code).hex() == "34334d08c800f1af261fec61ad580792487f1113de46147bb9c4587a167972ac"
    )


# A stand-in verifier that returns the word 1 for any input: PUSH1 1, PUSH0, MSTORE, then RETURN.
ACCEPT_ALL: Final = bytes.fromhex("60015f5260205ff3")


def _pre(*, verifier: bytes | None) -> bytes:
    """The funded sender and the exported contracts, with this code at the verifier, or none."""
    sender: list[rlp.Item] = [FUNDED_SENDER.address, b"", int_bytes(FUNDED_SENDER.balance), b"", []]
    contracts = [entry for address, entry in _accounts().items() if address != VERIFIER]
    if verifier is not None:
        contracts.append([VERIFIER, b"\x01", b"", verifier, []])
    return rlp.encode([sender, *contracts])


GAS: Final = 5_000_000


def _send(
    to: bytes,
    data: bytes,
    *,
    value: int = FEE,
    gas: int = GAS,
    chain_id: int = CHAIN_ID,
    verifier: bytes | None = CODES[VERIFIER],
) -> transactions.Run:
    """Run a call of the sender to a contract on the chain."""
    tx = _fee_market(to, value, data, gas=gas, chain_id=chain_id)
    return run(tx, _pre(verifier=verifier), chain_id)


def _reverted(result: transactions.Run) -> bool:
    """Whether the call failed with gas left, so by a revert and not by running out of gas."""
    return result.succeeded is False and result.gas_used < GAS


def _words(data: bytes) -> list[int]:
    """The data cut into 32-byte words, the last one padded with zeros on the right."""
    return [
        int.from_bytes(data[i : i + 32].ljust(32, b"\0"), "big") for i in range(0, len(data), 32)
    ]


def _logs(result: transactions.Run, at: bytes) -> list[tuple[list[bytes], bytes]]:
    """The logs that the contract at `at` emits in a type 2 receipt: the topics and data of each."""
    # The receipt also holds the log of the fee's transfer, which the system address emits.
    assert result.receipt[0] == 2
    logs = as_list(rlp.decode(result.receipt[1:]), 3)
    return [
        ([as_bytes(topic) for topic in as_list(log, 1)], as_bytes(log, 2))
        for log in as_list(logs)
        if as_bytes(log, 0) == at
    ]


@pytest.mark.parametrize(
    ("to", "data", "record", "gas"),
    [
        (VALIDATOR, VALIDATOR_REQUEST, SENDER + BLS + XMSS + EXTRA + SWEEP, GAS),
        (BUILDER, BUILDER_REQUEST, SENDER + BLS + XMSS, GAS),
        # Even the whole transaction has less than the 700,100 gas sufficient after verification.
        (BUILDER, BUILDER_REQUEST, SENDER + BLS + XMSS, 650_000),
    ],
    ids=["validator", "builder", "builder-650000"],
)
def test_a_proof_of_possession_passes_through_the_verifier(
    to: bytes, data: bytes, record: bytes, gas: int
) -> None:
    # Both contracts use the same signed prefix, even though the signature offsets differ.
    message = blocks.xmss_registration_message(CHAIN_ID, data[:48], data[48:88])
    assert message.hex() == as_str(MESSAGES, "chain_31337")
    result = _send(to, data, gas=gas)
    assert result.succeeded is True
    # The contract logs the record without topics: 150 bytes for a validator, 108 for a builder.
    assert _logs(result, to) == [([], record)]
    assert len(record) == (150 if to == VALIDATOR else 108)
    storage = account_of(result, to).storage
    assert storage.get(INHIBITOR_SLOT, 0) == 0
    assert storage[QUEUE_TAIL_SLOT] == 1
    # The first slot of the record: the sweep threshold of a validator, then the caller.
    first = int.from_bytes(SWEEP if to == VALIDATOR else b"", "big") << 240
    # Then the BLS key and the PQ data: 5 slots in all for a validator, 4 for a builder.
    words = [first | int.from_bytes(SENDER, "big"), *_words(record[20:148])]
    assert len(words) == (5 if to == VALIDATOR else 4)
    assert [storage.get(QUEUE_OFFSET + i, 0) for i in range(6)] == (words + [0, 0])[:6]


def test_builder_registration_runs_out_of_gas() -> None:
    # The same signed request at a lower limit leaves the queue empty and emits no record.
    result = _send(BUILDER, BUILDER_REQUEST, gas=600_000)
    assert result.succeeded is False
    assert result.gas_used == 600_000
    builder = account_of(result, BUILDER)
    assert builder.storage == {}
    assert builder.balance == 0
    assert _logs(result, BUILDER) == []


@pytest.mark.parametrize(("extra", "sweep"), [(bytes(40), SWEEP), (EXTRA, bytes(2))])
def test_validator_proof_excludes_extra_pq_data_and_sweep_threshold(
    extra: bytes, sweep: bytes
) -> None:
    # Change one unsigned field and submit the original signature to the real verifier.
    data = BLS + XMSS + extra + sweep + SIGNATURE
    assert _send(VALIDATOR, data).succeeded is True


@pytest.mark.parametrize(
    ("to", "data"),
    [(VALIDATOR, VALIDATOR_REQUEST), (BUILDER, BUILDER_REQUEST)],
    ids=["validator", "builder"],
)
def test_a_registration_reverts_without_a_valid_proof(to: bytes, data: bytes) -> None:
    # One bit flipped in a chain of the signature, after its leaf index and randomness.
    flipped = bytearray(data)
    flipped[len(data) - len(SIGNATURE) + 24] ^= 1
    assert _reverted(_send(to, bytes(flipped)))
    # The message binds the chain id, so the proof fails on another chain.
    assert _reverted(_send(to, data, chain_id=1))
    # A verifier without code returns no word, so the contract reverts.
    assert _reverted(_send(to, data, verifier=None))
    # The fee is fixed at 0.0005 ETH, and the contract takes no less.
    assert _reverted(_send(to, data, value=FEE - 1))
    # A request one byte longer has no code path.
    assert _reverted(_send(to, data + b"\x00"))


def test_a_consolidation_passes_without_a_proof() -> None:
    # Without the verifier, the consolidation still passes: it calls no verifier.
    result = _send(VALIDATOR, CONSOLIDATION, verifier=None)
    assert result.succeeded is True
    # The record gives the sweep threshold as zero.
    assert _logs(result, VALIDATOR) == [([], SENDER + CONSOLIDATION + bytes(2))]


def test_a_consolidation_reverts_with_pq_data_or_below_the_fee() -> None:
    assert _reverted(_send(VALIDATOR, CONSOLIDATION, value=FEE - 1))
    # A 128-byte call whose PQ data does not start with 32 zero bytes is no consolidation.
    assert _reverted(_send(VALIDATOR, BLS + b"\x01" + CONSOLIDATION[49:]))
    # The contract of builders has no consolidation.
    assert _reverted(_send(BUILDER, CONSOLIDATION))


def test_a_registration_with_a_consolidation_prefix_reverts() -> None:
    # Under a verifier that accepts every proof, a registration with any key passes.
    other_key = BLS + b"\x01" + VALIDATOR_REQUEST[49:]
    assert _send(VALIDATOR, other_key, verifier=ACCEPT_ALL).succeeded is True
    # PQ data that starts with 32 zero bytes marks a consolidation, never a registration.
    request = BLS + bytes(32) + VALIDATOR_REQUEST[80:]
    assert (len(VALIDATOR_REQUEST), len(BUILDER_REQUEST), len(request)) == (2394, 2352, 2394)
    assert _reverted(_send(VALIDATOR, request, verifier=ACCEPT_ALL))


def test_the_accounts_read_back_as_a_state() -> None:
    root = state_root(blocks.pq_registration_predeploys())
    assert len(root) == 32
    # The root of the empty trie, which a state without accounts has.
    assert root != bytes.fromhex("56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421")
