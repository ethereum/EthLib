"""The choice between the local payload and a builder's bid in Beacon API block production."""

import struct
from collections.abc import Sequence
from typing import Any

import pytest

from ethlib import consensus
from ethlib.errors import ConsensusError, SszError
from raising import raises

# The boost factors that the source requires every server to support.
PREFER_LOCAL = 0
PROFIT = 100
PREFER_BUILDER = 2**64 - 1
UINT64_MAX = 2**64 - 1
GWEI = 10**9
ALICE = bytes([0xA1]) * 48
BOB = bytes([0xB0]) * 48
# The slot of the block production requests below.
SLOT = 7
# The proposer's fee recipient, another address, and the proposer's target gas limit.
FEE_RECIPIENT = bytes([0xFE]) * 20
OTHER_RECIPIENT = bytes([0x0E]) * 20
GAS_LIMIT = 30_000_000


def _terms(
    *,
    pubkeys: Sequence[bytes] = (),
    cap: int = UINT64_MAX,
    min_bid: int = 0,
    boost: int = PROFIT,
) -> dict[str, Any]:
    """The terms of a bid, as the bindings write them."""
    return {
        "builder_pubkeys": list(pubkeys),
        "max_execution_payment": cap,
        "min_bid": min_bid,
        "builder_boost_factor": boost,
    }


def _bid(
    value: int,
    payment: int = 0,
    *,
    signer: bytes = ALICE,
    pubkeys: Sequence[bytes] = (),
    cap: int = UINT64_MAX,
    min_bid: int = 0,
    boost: int = PROFIT,
    fee_recipient: bytes = FEE_RECIPIENT,
    gas_limit: int = GAS_LIMIT,
    parent_gas_limit: int = GAS_LIMIT,
) -> dict[str, Any]:
    """A candidate bid in Gwei, signed by one key, under the given terms."""
    terms = _terms(pubkeys=pubkeys, cap=cap, min_bid=min_bid, boost=boost)
    # By default the bid pays the proposer's fee recipient and keeps the gas limit at the target.
    return {
        "signer": signer,
        "value": value,
        "execution_payment": payment,
        "fee_recipient": fee_recipient,
        "gas_limit": gas_limit,
        "parent_gas_limit": parent_gas_limit,
        "terms": terms,
    }


def _select(
    local_value: int,
    bids: Sequence[dict[str, Any]],
    *,
    fee_recipient: bytes = FEE_RECIPIENT,
    target: int = GAS_LIMIT,
) -> dict[str, Any] | None:
    """The bid that a proposer with a fee recipient and a target gas limit commits to, or None."""
    return consensus.api_select_payload(fee_recipient, target, local_value, bids)


# The v3 rule, in Wei: the local payload wins when it pays at least the boosted builder value.
@pytest.mark.parametrize(
    ("local", "builder", "boost", "expected"),
    [
        # 90 * (1.05e18 // 100) = 9.45e17 <= 1e18, so the local payload wins.
        (10**18, 105 * 10**16, 90, True),
        # A factor of 90 at an exact tie keeps the local payload, and one Wei less loses it.
        (9 * 10**17, 10**18, 90, True),
        (9 * 10**17 - 1, 10**18, 90, False),
        # Factor 0 keeps the local payload whatever the builder pays, even against nothing.
        (0, 10**30, PREFER_LOCAL, True),
        # Factor 100 is profit maximization: the larger value wins, and the local one wins a tie.
        (10**18, 10**18, PROFIT, True),
        (10**18, 10**18 + 100, PROFIT, False),
        # The builder value is rounded down to a multiple of 100 Wei before the factor applies.
        (10**18, 10**18 + 99, PROFIT, True),
        # Factor 2**64 - 1 on 100 Wei outweighs a local payload of 10**19 Wei.
        (10**19, 100, PREFER_BUILDER, False),
        # A builder value below 100 Wei rounds down to nothing, whatever the factor.
        (0, 99, PREFER_BUILDER, True),
    ],
)
def test_prefer_local_v3(local: int, builder: int, boost: int, expected: bool):
    assert consensus.api_prefer_local_v3(local, builder, boost) is expected


def test_prefer_local_v3_boost_out_of_range():
    with raises(ConsensusError, f"expected an int below {2**64}, got {2**64}") as info:
        consensus.api_prefer_local_v3(0, 0, 2**64)
    assert info.value.code == 0


@pytest.mark.parametrize(
    ("value", "payment", "cap", "expected"),
    [
        # The payment counts up to the cap, and adds nothing above it.
        (40_000_000, 5_000_000, 2_000_000, 42_000_000),
        (40_000_000, 2_000_000, 2_000_000, 42_000_000),
        (40_000_000, 1_000_000, 2_000_000, 41_000_000),
        (40_000_000, 0, 0, 40_000_000),
        # The sum saturates at 2**64 - 1 instead of wrapping.
        (UINT64_MAX, UINT64_MAX, UINT64_MAX, UINT64_MAX),
        (UINT64_MAX - 1, 1, 1, UINT64_MAX),
        (UINT64_MAX - 1, 2, 2, UINT64_MAX),
    ],
)
def test_capped_bid_value(value: int, payment: int, cap: int, expected: int):
    assert consensus.api_capped_bid_value(_bid(value, payment, cap=cap)) == expected


@pytest.mark.parametrize(
    ("bid", "expected"),
    [
        # The floor reads the capped value: 42e6 >= 30e6, and 45e6 < 50e6.
        (_bid(40_000_000, 5_000_000, cap=2_000_000, min_bid=30_000_000), True),
        (_bid(45_000_000, min_bid=50_000_000), False),
        # A payment above the cap does not lift a bid over the floor.
        (_bid(40_000_000, 10_000_000, cap=0, min_bid=40_000_001), False),
        (_bid(40_000_000, min_bid=40_000_000), True),
        # An empty key list accepts any signer; a non-empty one only its own keys.
        (_bid(1, signer=BOB), True),
        (_bid(1, signer=BOB, pubkeys=[ALICE]), False),
        (_bid(1, signer=BOB, pubkeys=[ALICE, BOB]), True),
    ],
)
def test_bid_accepted(bid: dict[str, Any], expected: bool):
    assert consensus.api_bid_accepted(bid) is expected


def test_select_payload_example():
    # Local values in Wei: bid A weighs 4.2e9 hundredths of a Gwei, and bid B is below its floor.
    a = _bid(40_000_000, 5_000_000, cap=2_000_000, min_bid=30_000_000)
    b = _bid(45_000_000, min_bid=50_000_000)
    assert _select(41_000_000 * GWEI, [a, b]) == a
    # With a local build worth 42e6 Gwei the weights tie, and the local build wins.
    assert _select(42_000_000 * GWEI, [a, b]) is None
    # One Wei less and bid A wins again: the comparison is exact, in Wei.
    assert _select(42_000_000 * GWEI - 1, [a, b]) == a


def test_select_payload_no_bid():
    assert _select(0, []) is None
    assert _select(0, [_bid(10, min_bid=11)]) is None


def test_select_payload_boundary_factors():
    # Factor 0 weighs nothing, so the local payload wins even when it is worth nothing.
    assert _select(0, [_bid(UINT64_MAX, boost=PREFER_LOCAL)]) is None
    # Factor 2**64 - 1 on a 1 Gwei bid beats a local payload below (2**64 - 1) / 100 Gwei.
    favored = _bid(1, boost=PREFER_BUILDER)
    tie = UINT64_MAX * GWEI // 100
    assert _select(tie - 1, [favored]) == favored
    assert _select(tie, [favored]) is None
    # The weight of the largest bid fills 128 bits without overflow.
    largest = _bid(UINT64_MAX, UINT64_MAX, boost=PREFER_BUILDER)
    tie = UINT64_MAX * UINT64_MAX * GWEI // 100
    assert _select(tie - 1, [largest]) == largest
    assert _select(tie, [largest]) is None


def test_select_payload_heaviest_and_first():
    light = _bid(10, signer=ALICE)
    heavy = _bid(11, signer=BOB)
    # The heaviest bid wins, wherever it stands.
    assert _select(0, [light, heavy]) == heavy
    assert _select(0, [heavy, light]) == heavy
    # The source does not order two bids of one weight; EthLib keeps the first in the list.
    twin = _bid(11, signer=ALICE)
    assert _select(0, [heavy, twin]) == heavy
    assert _select(0, [twin, heavy]) == twin
    # A refused bid never wins, however heavy.
    refused = _bid(1000, signer=BOB, pubkeys=[ALICE])
    assert _select(0, [refused, light]) == light


def test_select_payload_factor_weighs_value():
    # A boost of 200 doubles a bid's weight, so 6 Gwei at 200 beats 11 Gwei at 100.
    boosted = _bid(6, boost=200, signer=ALICE)
    plain = _bid(11, signer=BOB)
    assert _select(0, [plain, boosted]) == boosted


def test_select_payload_payment_above_cap():
    # Capped at 5, both bids weigh 15 and the rival, first, wins; uncapped, the raised bid would.
    rival = _bid(15, signer=BOB)
    capped = _bid(10, 5, cap=5, signer=ALICE)
    assert _select(0, [rival, capped]) == rival
    raised = _bid(10, UINT64_MAX, cap=5, signer=ALICE)
    assert _select(0, [rival, raised]) == rival
    # Under gossip terms the whole payment counts, so the same payment wins.
    gossip = _bid(10, UINT64_MAX, signer=ALICE)
    assert _select(0, [rival, gossip]) == gossip


def test_select_payload_fee_recipient():
    # A bid that pays another address never wins, however heavy.
    stranger = _bid(1000, signer=BOB, fee_recipient=OTHER_RECIPIENT)
    light = _bid(10, signer=ALICE)
    assert _select(0, [stranger, light]) == light
    assert _select(0, [stranger]) is None
    # The same bids under a proposer whose fee recipient the heavy one pays.
    assert _select(0, [stranger, light], fee_recipient=OTHER_RECIPIENT) == stranger


# Values worked out by hand from the rule of the gas limit.
# From a parent's limit p, a block moves at most d = max(floor(p / 1024) - 1, 0) toward the target.
# For p = 30_000_000, floor(p / 1024) = 29_296, so d = 29_295.
@pytest.mark.parametrize(
    ("parent", "target", "gas_limit", "expected"),
    [
        # A target above p + d: the bid must take p + d = 30_029_295, no less and no more.
        (30_000_000, 36_000_000, 30_029_295, True),
        (30_000_000, 36_000_000, 30_029_294, False),
        (30_000_000, 36_000_000, 30_029_296, False),
        (30_000_000, 36_000_000, 36_000_000, False),
        # A target below p - d: the bid must take p - d = 29_970_705.
        (30_000_000, 20_000_000, 29_970_705, True),
        (30_000_000, 20_000_000, 29_970_706, False),
        # A target within one step is the gas limit itself, and the parent's limit is not.
        (30_000_000, 30_000_100, 30_000_100, True),
        (30_000_000, 30_000_100, 30_000_000, False),
        # Below 2048 the step is 0, so the bid keeps the parent's limit whatever the target.
        (1_000, 2_000, 1_000, True),
        (1_000, 2_000, 1_001, False),
        # An upper bound p + d past 2**64 - 1 fails the check, so even the target is refused.
        (UINT64_MAX, UINT64_MAX, UINT64_MAX, False),
    ],
)
def test_select_payload_gas_limit(parent: int, target: int, gas_limit: int, expected: bool):
    bid = _bid(10, gas_limit=gas_limit, parent_gas_limit=parent)
    assert (_select(0, [bid], target=target) == bid) is expected


def test_select_payload_rejects_bad_amount():
    message = f"value: expected an int below {2**64}, got {2**64}"
    with raises(ConsensusError, message) as info:
        _select(0, [_bid(2**64)])
    assert info.value.code == 0


@pytest.mark.parametrize(
    ("field", "bad", "message"),
    [
        ("fee_recipient", bytes(19), "expected 20 bytes, got 19"),
        ("gas_limit", 2**64, f"expected an int below {2**64}, got {2**64}"),
        ("parent_gas_limit", 2**64, f"expected an int below {2**64}, got {2**64}"),
    ],
)
def test_select_payload_rejects_bad_bid_field(field: str, bad: bytes | int, message: str):
    bid = _bid(10)
    bid[field] = bad
    with raises(ConsensusError, f"{field}: {message}") as info:
        _select(0, [bid])
    assert info.value.code == 0


def test_select_payload_rejects_bad_proposer():
    # The proposer's fee recipient is 20 bytes, and its target gas limit is below 2**64.
    with raises(ConsensusError, "expected 20 bytes, got 19") as info:
        _select(0, [], fee_recipient=bytes(19))
    assert info.value.code == 0
    with raises(ConsensusError, f"expected an int below {2**64}, got {2**64}") as info:
        _select(0, [], target=2**64)
    assert info.value.code == 0


def _offsets(parts: Sequence[bytes]) -> bytes:
    """The SSZ encoding of a list of variable-size elements: their offsets, then their bytes."""
    head = 4 * len(parts)
    offsets = []
    for part in parts:
        offsets.append(struct.pack("<I", head))
        head += len(part)
    return b"".join(offsets) + b"".join(parts)


def _entry(
    url: bytes,
    pubkeys: Sequence[bytes],
    cap: int,
    min_bid: int,
    boost: int,
    auth: bytes = b"auth",
    slot: int = SLOT,
) -> bytes:
    """The SSZ encoding of a builder entry, authenticated with some data for a slot."""
    message = struct.pack("<IQ", 12, slot) + auth
    signed = struct.pack("<I", 100) + bytes(96) + message
    fixed = 4 + 4 + 4 + 24
    keys = b"".join(pubkeys)
    return (
        struct.pack("<III", fixed, fixed + len(url), fixed + len(url) + len(signed))
        + struct.pack("<QQQ", cap, min_bid, boost)
        + url
        + signed
        + keys
    )


def _config(min_bid: int, boost: int, entries: Sequence[bytes]) -> bytes:
    """The SSZ encoding of a builder configuration."""
    return struct.pack("<QQI", min_bid, boost, 20) + _offsets(entries)


def test_builder_config_terms():
    entries = [
        _entry(b"https://a.example", [ALICE], 2_000_000, 30_000_000, PROFIT),
        _entry(b"https://b.example", [], 0, 0, PREFER_BUILDER),
    ]
    gossip, terms = consensus.api_builder_config_terms(
        _config(10_000_000, PREFER_LOCAL, entries), SLOT
    )
    # Bids received on gossip accept any builder, and count their whole execution payment.
    assert gossip == _terms(cap=UINT64_MAX, min_bid=10_000_000, boost=PREFER_LOCAL)
    assert terms == [
        _terms(pubkeys=[ALICE], cap=2_000_000, min_bid=30_000_000, boost=PROFIT),
        _terms(cap=0, min_bid=0, boost=PREFER_BUILDER),
    ]


def test_builder_config_terms_empty():
    gossip, terms = consensus.api_builder_config_terms(_config(0, PROFIT, []), SLOT)
    assert gossip == _terms(cap=UINT64_MAX, min_bid=0, boost=PROFIT)
    assert terms == []


def test_builder_config_skips_malformed_entries():
    # An empty URL or authentication data, or another slot, gives no bid and fails no request.
    entries = [
        _entry(b"", [], 0, 0, PROFIT),
        _entry(b"https://a.example", [], 1, 2, 3),
        _entry(b"https://b.example", [], 0, 0, PROFIT, auth=b""),
        _entry(b"https://c.example", [], 0, 0, PROFIT, slot=SLOT + 1),
        # A second request with the URL and data of an earlier one is dropped.
        _entry(b"https://a.example", [], 4, 5, 6),
        # The same URL with other data is another request.
        _entry(b"https://a.example", [], 7, 8, 9, auth=b"other"),
    ]
    gossip, terms = consensus.api_builder_config_terms(_config(5, PROFIT, entries), SLOT)
    assert gossip == _terms(cap=UINT64_MAX, min_bid=5, boost=PROFIT)
    assert terms == [_terms(cap=1, min_bid=2, boost=3), _terms(cap=7, min_bid=8, boost=9)]


@pytest.mark.parametrize(
    ("data", "message"),
    [
        # Bytes cut short of the fixed part.
        (
            _config(0, PROFIT, [])[:-1],
            "input rejected: EthLib.Serialization.Ssz.Err.scopeTooSmall 20 19",
        ),
        # A URL of 2049 bytes, one above the limit.
        (
            _config(0, PROFIT, [_entry(b"u" * 2049, [], 0, 0, PROFIT)]),
            "input rejected: EthLib.Serialization.Ssz.Err.overLimit 2048 2049",
        ),
        # 65 keys in one entry, one above the limit.
        (
            _config(0, PROFIT, [_entry(b"u", [ALICE] * 65, 0, 0, PROFIT)]),
            "input rejected: EthLib.Serialization.Ssz.Err.overLimit 64 65",
        ),
        # 65 entries, one above the limit.
        (
            _config(0, PROFIT, [_entry(b"u", [], 0, 0, PROFIT)] * 65),
            "input rejected: EthLib.Serialization.Ssz.Err.overLimit 64 65",
        ),
    ],
)
def test_builder_config_rejects_bad_bytes(data: bytes, message: str):
    with raises(SszError, message):
        consensus.api_builder_config_terms(data, SLOT)


# A builder configuration built from the examples of ethereum/beacon-APIs.
# The source is pinned in tests/sources.toml.
# Each field takes the example of the field, or of its type where the field has none.
# Commit: 64763d44e4ed09eef432c5b94d9688a444064b13
# Files: types/gloas/builder_entry.yaml, types/gloas/request_auth.yaml, types/primitive.yaml
# The source gives no example of a list of keys, so the list holds the one example key.
EXAMPLE_PUBKEY = (
    "0x93247f2209abcacf57b75a51dafae777f9dd38bc7053d1af526f220a7489a6d3"
    "a2753e5f3e8b1cfe39b56f43611df74a"
)
EXAMPLE_SIGNATURE = (
    "0x1b66ac1fb663c9bc59509846d6ec05345bd908eda73e670af888da41af171505"
    "cc411d61252fb6cb3fa0017b679f8bb2305b26a285fa2737f175668d0dff91cc"
    "1b66ac1fb663c9bc59509846d6ec05345bd908eda73e670af888da41af171505"
)
# The slot of the example's authentication, the example of a Uint64.
EXAMPLE_SLOT = 1
EXAMPLE_CONFIG = {
    "min_bid": "10000000",
    "builder_boost_factor": "100",
    "builders": [
        {
            "url": "https://builder.example.com",
            "auth": {
                "message": {"data": "0x1234567890abcdef", "slot": "1"},
                "signature": EXAMPLE_SIGNATURE,
            },
            "builder_pubkeys": [EXAMPLE_PUBKEY],
            "max_execution_payment": "1000000000",
            "min_bid": "10000000",
            "builder_boost_factor": "100",
        }
    ],
}


def _entry_json(url: object) -> dict[str, Any]:
    """The JSON of the builder entry that `_entry(url.encode(), [], 1, 2, 3)` encodes."""
    return {
        "url": url,
        "auth": {
            "message": {"data": "0x" + b"auth".hex(), "slot": str(SLOT)},
            "signature": "0x" + "00" * 96,
        },
        "builder_pubkeys": [],
        "max_execution_payment": "1",
        "min_bid": "2",
        "builder_boost_factor": "3",
    }


def _entry_ssz(document: object) -> bytes:
    """The SSZ bytes of the builder entry that a JSON document holds, or SszError."""
    return consensus.api_ssz("mainnet", "glamsterdam", "BuilderEntry", document)


def test_builder_config_example_round_trip():
    data = consensus.api_ssz("mainnet", "glamsterdam", "BuilderConfig", EXAMPLE_CONFIG)
    assert consensus.api_json("mainnet", "glamsterdam", "BuilderConfig", data) == EXAMPLE_CONFIG
    gossip, terms = consensus.api_builder_config_terms(data, EXAMPLE_SLOT)
    assert gossip == _terms(min_bid=10_000_000)
    assert terms == [
        _terms(pubkeys=[bytes.fromhex(EXAMPLE_PUBKEY[2:])], cap=1_000_000_000, min_bid=10_000_000)
    ]


@pytest.mark.parametrize(
    "url",
    [
        "https://builder.example.com",
        # A URL that looks like hex is text all the same.
        "0x12",
        "0x" + b"https://a.example".hex(),
        "https://bücher.example/",
        # The codec holds an empty URL; the source makes it invalid, so production skips its entry.
        "",
        # 2048 bytes in UTF-8, the limit.
        "é" * 1024,
    ],
)
def test_builder_entry_url_is_utf8_text(url: str):
    data = _entry_ssz(_entry_json(url))
    assert data == _entry(url.encode(), [], 1, 2, 3)
    assert consensus.api_json("mainnet", "glamsterdam", "BuilderEntry", data) == _entry_json(url)


@pytest.mark.parametrize(
    ("url", "message"),
    [
        # 2049 bytes in UTF-8, one over the limit, though only 1025 characters.
        (
            "é" * 1024 + "a",
            "document rejected: EthLib.Serialization.Ssz.Err.documentOverLimit 2048 2049",
        ),
        # "h" has a text form, so its decimal form is refused.
        (["104"], "document rejected: EthLib.Serialization.Ssz.Err.typeMismatch"),
        # A byte with no text form reads as digits, and the URL then refuses it.
        (["255"], "document rejected: EthLib.Serialization.Ssz.Err.notUtf8"),
    ],
)
def test_builder_entry_url_rejects(url: object, message: str):
    with raises(SszError, message):
        _entry_ssz(_entry_json(url))


@pytest.mark.parametrize(
    "url",
    [
        b"\xff",
        # A sequence cut short.
        b"\xc3",
        # An overlong encoding of "/".
        b"\xc0\xaf",
        # A surrogate.
        b"\xed\xa0\x80",
    ],
)
def test_builder_entry_url_rejects_bytes_not_utf8(url: bytes):
    data = _entry(url, [], 1, 2, 3)
    message = "input rejected: EthLib.Serialization.Ssz.Err.notUtf8"
    with raises(SszError, message):
        consensus.api_json("mainnet", "glamsterdam", "BuilderEntry", data)
    # Such bytes are no URL of the source, so the body cannot be decoded, unlike an empty URL.
    with raises(SszError, message):
        consensus.api_builder_config_terms(_config(0, PROFIT, [data]), SLOT)


# A builder preferences entry built from the examples of ethereum/beacon-APIs.
# The source is pinned in tests/sources.toml.
# Each field takes the example of the field, or of its type where the field has none.
# Commit: 64763d44e4ed09eef432c5b94d9688a444064b13
# File: types/gloas/builder_preferences_entry.yaml
# File: types/gloas/request_auth.yaml
# File: types/primitive.yaml
EXAMPLE_PREFERENCES_ENTRY = {
    "proposer_pubkey": EXAMPLE_PUBKEY,
    "url": "https://builder.example.com",
    "auth": {
        "message": {"data": "0x1234567890abcdef", "slot": "1"},
        "signature": EXAMPLE_SIGNATURE,
    },
    "max_execution_payment": "1000000000",
}


def test_builder_preferences_entry_example_layout():
    data = consensus.api_ssz(
        "mainnet", "glamsterdam", "BuilderPreferencesEntry", EXAMPLE_PREFERENCES_ENTRY
    )
    url = b"https://builder.example.com"
    message = struct.pack("<IQ", 12, 1) + bytes.fromhex("1234567890abcdef")
    signed = struct.pack("<I", 100) + bytes.fromhex(EXAMPLE_SIGNATURE[2:]) + message
    # The fixed part: the key, the offsets of the URL and the authentication, and the cap.
    fixed = 48 + 4 + 4 + 8
    expected = (
        bytes.fromhex(EXAMPLE_PUBKEY[2:])
        + struct.pack("<IIQ", fixed, fixed + len(url), 1_000_000_000)
        + url
        + signed
    )
    assert data == expected
    assert (
        consensus.api_json("mainnet", "glamsterdam", "BuilderPreferencesEntry", data)
        == EXAMPLE_PREFERENCES_ENTRY
    )


def test_no_builder_preferences_entry_before_gloas():
    with raises(SszError, "no container BuilderPreferencesEntry at fusaka"):
        consensus.api_ssz("mainnet", "fusaka", "BuilderPreferencesEntry", EXAMPLE_PREFERENCES_ENTRY)
