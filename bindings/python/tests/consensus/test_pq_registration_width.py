"""The last bytes of a Heze registration through the PQ upgrade."""

from typing import Final

import pytest

from ethlib import consensus
from ethlib.networking import snappy

from .test_heze_pq_registration import BUILDER, OPERATIONS, PRESET, VALIDATOR, _config, _request
from .test_pq_transition import _offset

# Both Heze vectors register index one first, with this key, then index zero.
# The keys here test the byte layout and do not need to verify a signature.
FIRST: Final = b"\x22" * 40
SECOND: Final = FIRST[:-1] + b"\x23"
ROOT: Final = b"\x33" * 39 + b"\x34"


@pytest.mark.parametrize(("handler", "role"), [(VALIDATOR, "validators"), (BUILDER, "builders")])
def test_last_key_byte_distinguishes_registrations(handler: str, role: str) -> None:
    """The same key is ignored, but changing just its last byte registers a second key."""
    name = f"process_{handler}__registrations_for_two_{role}"
    case = OPERATIONS / handler / "pyspec_tests" / name
    pre = snappy.decompress((case / "pre.ssz_snappy").read_bytes())
    post = snappy.decompress((case / "post.ssz_snappy").read_bytes())
    config = _config(case)
    request = _request(handler, case)
    # The 20-byte source and 48-byte BLS key select an eligible validator or builder.
    # A validator also gives a VRF root and a two-byte sweep threshold.
    suffix = ROOT + request[-2:] if handler == VALIDATOR else b""

    def register(key: bytes) -> bytes:
        changed = request[:68] + key + suffix
        return consensus.process_operation(
            PRESET, "hegota", handler, pre, changed, True, config, True
        )

    # A different root cannot make a duplicate validator key eligible.
    assert register(FIRST) == pre
    got = register(SECOND)
    # The last variable field with data ends in the new registration.
    # The key follows the validator index or the builder BLS key.
    at = len(post) - (106 - 8 if handler == VALIDATOR else 96 - 48)
    data = SECOND + (ROOT if handler == VALIDATOR else b"")
    assert post[at : at + len(data)] == b"\x33" * len(data)
    assert got == post[:at] + data + post[at + len(data) :]

    # PQ compute_validators and compute_builders keep registry order.
    # The key comes first in each record, followed by the root for validators only.
    pq = consensus.upgrade_state(PRESET, "pq", got)
    start = _offset(pq, role)
    size = 40 + 40 + 32 + 8 + 1 + 4 * 8 if handler == VALIDATOR else 40 + 1 + 20 + 3 * 8
    assert pq[start : start + len(data)] == data
    assert pq[start + size : start + size + 40] == FIRST
