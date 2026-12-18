"""An empty Hegotá block that drains both full registration queues under EIP-8483."""

from hashlib import sha256
from typing import Final

from ethlib.cryptography.keccak import keccak256
from ethlib.execution import blocks, fees
from ethlib.serialization import rlp
from ethlib.state import state_root
from frame_transactions import int_bytes
from rlp_items import as_int, as_list

from .test_pq_registration_predeploys import (
    BLS,
    BUILDER,
    CHAIN_ID,
    CODES,
    EXTRA,
    QUEUE_OFFSET,
    QUEUE_TAIL_SLOT,
    SENDER,
    SWEEP,
    VALIDATOR,
    XMSS,
    _words,
)

# EIP-8483, Constants, System process and Block access list size limit.
# https://github.com/ethereum/EIPs/blob/d2bd6d427490825147734314238257fd69b8e35e/EIPS/eip-8483.md#execution-layer
COUNT: Final = 1024
FORK: Final = "hegota"
GAS_LIMIT: Final = 5000

# The other end-of-block calls of EIP-7002, EIP-8282 and EIP-7251 touch these contracts.
# Each contains STOP, so it returns no requests.
OTHER_REQUESTS: Final = [
    bytes.fromhex("00000961ef480eb55e80d19ad83579a64c007002"),
    bytes.fromhex("000064d678505ad48f8ccb093bc65613800e8282"),
    bytes.fromhex("0000bbddc7ce488642fb579f8b00f3a590007251"),
    bytes.fromhex("0000bff46984e3725691fa540a8c7589300d8282"),
]
# The calls of EIP-2935 and EIP-4788 also touch their addresses even without code.
START_CALLS: Final = [
    bytes.fromhex("0000f90827f1c53a10cb7a02335b175320002935"),
    bytes.fromhex("000f3df6d732807ef1319fb7b8bb8522d0beac02"),
]


def test_full_dequeue_at_minimum_gas_limit() -> None:
    """The two system calls add 9224 items to the list without using any block gas."""
    pre: list[rlp.Item] = [[a, b"\x01", b"", b"\x00", []] for a in OTHER_REQUESTS]
    post = list(pre)
    bal: list[rlp.Item] = [[a, [], [], [], [], []] for a in OTHER_REQUESTS + START_CALLS]
    hashes = []
    for addr, data, sweep, kind in (
        (VALIDATOR, BLS + XMSS + EXTRA, SWEEP, b"\x05"),
        (BUILDER, BLS + XMSS, b"", b"\x06"),
    ):
        # Seed the queue with copies of one record from the proof of possession test.
        # The first slot holds the caller below the sweep threshold, which only validators have.
        first = (int.from_bytes(sweep, "big") << 240) | int.from_bytes(SENDER, "big")
        words = [first, *_words(data)] * COUNT
        storage: list[rlp.Item] = [
            [key.to_bytes(32, "big"), int_bytes(w)]
            for key, w in enumerate(words, QUEUE_OFFSET)
            if w
        ]
        # Draining a queue resets its tail and leaves the record slots in storage.
        tail: rlp.Item = [QUEUE_TAIL_SLOT.to_bytes(32, "big"), int_bytes(COUNT)]
        code = [addr, b"\x01", b"", CODES[addr]]
        pre.append([*code, [tail, *storage]])
        post.append([*code, storage])
        hashes.append(sha256(kind + (SENDER + data + sweep) * COUNT).digest())
        # The list holds the inhibitor and head reads, every record slot and the tail write.
        # The block has no transactions, so the system calls after them have index one.
        reads: list[rlp.Item] = [b"", b"\x02"]
        reads.extend(int_bytes(i) for i in range(QUEUE_OFFSET, QUEUE_OFFSET + len(words)))
        bal.append([addr, [[b"\x03", [[b"\x01", b""]]]], reads, [], [], []])

    state = rlp.encode(pre)
    genesis = blocks.genesis_block(
        FORK,
        state,
        coinbase=bytes(20),
        difficulty=0,
        gas_limit=GAS_LIMIT,
        timestamp=0,
        extra_data=b"",
        mix_hash=bytes(32),
        nonce=bytes(8),
    )
    parent = as_list(rlp.decode(genesis), 0)
    raw = rlp.encode(parent)
    # Build the child header directly from the expected state, requests and access list.
    header = list(parent)
    header[0] = blocks.header_hash(FORK, raw)
    header[3] = state_root(rlp.encode(post))
    header[8] = int_bytes(1)
    header[11] = int_bytes(12)
    header[15] = int_bytes(fees.calculate_base_fee_per_gas(GAS_LIMIT, 0, as_int(parent[15])))
    header[19] = b"\x01" * 32
    header[20] = sha256(b"".join(hashes)).digest()
    header[21] = keccak256(rlp.encode(bal))
    header[22] = int_bytes(1)
    config = {
        "chainId": CHAIN_ID,
        "depositContractAddress": "0x" + "00" * 20,
        "activations": [["frontier", "block", 0], [FORK, "time", 0]],
    }
    block = rlp.encode([header, [], [], []])
    root, _ = blocks.state_transition(config, state, [(FORK, raw, [])], FORK, block)
    assert root == header[3]
