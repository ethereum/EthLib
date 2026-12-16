"""Status and BlockRangeUpdate of the eth capability, against hand-built messages."""

import pytest

from ethlib.execution.network import (
    BLOCK_RANGE_UPDATE,
    STATUS,
    EthWireError,
    check_status,
    decode_message,
)
from ethlib.networking import forkid
from ethlib.networking.forkid import BLOCK
from ethlib.serialization import rlp
from raising import raises

# The forms come from execution/eth.md of ethereum/devp2p at the pin.
# The sections are "Status (0x00)" and "BlockRangeUpdate (0x11)".
# EIP-7642 "Status message changes" gives the rest.
# No official vectors exist, so each message is RLP built here.

GENESIS = bytes.fromhex("d4e56740f876aef8c010b86a40d5f56745a118d0906a34e69aec8c0db1cb8fa3")
LATEST_HASH = bytes(range(32))

# The chain of EIP-2124 "Test Cases": mainnet up to Petersburg.
FORK_SCHEDULE = forkid.fork_schedule(
    GENESIS,
    0,
    [
        ("frontier", BLOCK, 0),
        ("homestead", BLOCK, 1_150_000),
        ("daoFork", BLOCK, 1_920_000),
        ("tangerineWhistle", BLOCK, 2_463_000),
        ("spuriousDragon", BLOCK, 2_675_000),
        ("byzantium", BLOCK, 4_370_000),
        ("petersburg", BLOCK, 7_280_000),
    ],
)
HEAD = 7_987_396
# The identifier of that chain at HEAD, from EIP-2124 "Test Cases".
FORK_ID: list[rlp.Item] = [bytes.fromhex("668db0af"), b""]


def _p(n: int) -> bytes:
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


def _status68(version: int = 68, fork_id: list[rlp.Item] = FORK_ID) -> bytes:
    td = 17_179_869_184
    return rlp.encode([_p(version), _p(1), _p(td), LATEST_HASH, GENESIS, fork_id])


def _status69(
    version: int = 69, fork_id: list[rlp.Item] = FORK_ID, earliest: int = 0, latest: int = HEAD
) -> bytes:
    return rlp.encode(
        [
            _p(version),
            _p(1),
            GENESIS,
            fork_id,
            _p(earliest),
            _p(latest),
            LATEST_HASH,
        ]
    )


def test_status68_round_trip() -> None:
    assert decode_message(68, STATUS, _status68()) == _status68()


@pytest.mark.parametrize("version", [69, 70, 71, 72])
def test_status69_round_trip(version: int) -> None:
    data = _status69(version)
    assert decode_message(version, STATUS, data) == data


def test_eth68_rejects_status69() -> None:
    with raises(EthWireError, "message data is not RLP of the expected shape") as info:
        decode_message(68, STATUS, _status69(68))
    assert info.value.code == 2


@pytest.mark.parametrize("version", [69, 70, 71, 72])
def test_later_versions_reject_status68(version: int) -> None:
    with raises(EthWireError, "message data is not RLP of the expected shape") as info:
        decode_message(version, STATUS, _status68(version))
    assert info.value.code == 2


def test_block_range_update() -> None:
    data = rlp.encode([b"", _p(HEAD), LATEST_HASH])
    assert decode_message(69, BLOCK_RANGE_UPDATE, data) == data
    # eth/68 does not use the ID 0x11.
    with raises(
        EthWireError, "message ID 17 is not used by this eth version, or not read by EthLib yet"
    ) as info:
        decode_message(68, BLOCK_RANGE_UPDATE, data)
    assert info.value.code == 1


@pytest.mark.parametrize(
    "data",
    [
        rlp.encode([b"", _p(HEAD)]),  # two fields
        rlp.encode([b"\x00", _p(HEAD), LATEST_HASH]),  # a scalar with a leading zero byte
        rlp.encode([b"", _p(HEAD), LATEST_HASH[:31]]),  # a hash of 31 bytes
    ],
)
def test_malformed_block_range_update(data: bytes) -> None:
    with raises(EthWireError, "message data is not RLP of the expected shape") as info:
        decode_message(69, BLOCK_RANGE_UPDATE, data)
    assert info.value.code == 2


def test_unknown_message_id() -> None:
    with raises(
        EthWireError, "message ID 22 is not used by this eth version, or not read by EthLib yet"
    ) as info:
        decode_message(69, 0x16, rlp.encode([]))
    assert info.value.code == 1


def test_unknown_version() -> None:
    with raises(EthWireError, "eth/67 is not a version that EthLib specifies") as info:
        decode_message(67, STATUS, _status68(67))
    assert info.value.code == 0


@pytest.mark.parametrize(
    "version, data", [(68, _status68()), (69, _status69()), (72, _status69(72))]
)
def test_status_accepted(version: int, data: bytes) -> None:
    check_status(version, FORK_SCHEDULE, HEAD, 0, data)


@pytest.mark.parametrize(
    "version, data, code, message",
    [
        # The Status announces another version than the negotiated one.
        (69, _status69(70), 101, "Status announces version 70, not the negotiated one"),
        (68, _status68(67), 101, "Status announces version 67, not the negotiated one"),
        # A remote of Rinkeby at Petersburg: incompatible, EIP-2124 "Test Cases".
        (
            69,
            _status69(fork_id=[bytes.fromhex("afec6b27"), b""]),
            102,
            "fork identifier refused: chains are incompatible, or the local node is stale",
        ),
        # The range starts after its end.
        (
            69,
            _status69(earliest=HEAD + 1),
            103,
            "block range starts at 7987397, after its end 7987396",
        ),
        # The Status of eth/69 on eth/68.
        (68, _status69(68), 2, "message data is not RLP of the expected shape"),
    ],
)
def test_status_refused(version: int, data: bytes, code: int, message: str) -> None:
    with raises(EthWireError, message) as info:
        check_status(version, FORK_SCHEDULE, HEAD, 0, data)
    assert info.value.code == code


def test_decode_rejects_non_bytes() -> None:
    with raises(TypeError, "data must be bytes"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        decode_message(69, STATUS, "data")  # ty: ignore[invalid-argument-type]
