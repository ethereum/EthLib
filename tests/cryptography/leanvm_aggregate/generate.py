"""Prove the two indexed attestations of the minimal PQ surround vote with leanVM."""

import struct
import sys
from hashlib import sha256
from pathlib import Path

import py_lean_pq as pq

import snappy

HERE = Path(__file__).resolve().parent


def root(*fields: bytes) -> bytes:
    """Merkleize a container whose fields fit one chunk or are already roots."""
    leaves = [field.ljust(32, b"\0") for field in fields]
    leaves.extend([bytes(32)] * ((1 << (len(fields) - 1).bit_length()) - len(fields)))
    while len(leaves) > 1:
        leaves = [
            sha256(left + right).digest()
            for left, right in zip(leaves[::2], leaves[1::2], strict=True)
        ]
    return leaves[0]


def message(state: bytes, data: bytes) -> bytes:
    """Derive the padded signing root independently of EthLib."""
    # Both targets use the current fork version because the fork epoch is zero.
    assert state[56:64] == bytes(8)
    fork_data = root(state[52:56], state[8:40])
    domain = bytes.fromhex("01000000") + fork_data[:28]
    # The five field roots are the slot, index, head, source checkpoint and target checkpoint.
    source = root(data[48:56], data[56:88])
    target = root(data[88:96], data[96:128])
    vote = root(data[:8], data[8:16], data[16:48], source, target)
    return root(vote, domain) + bytes(8)


def prove(state: bytes, vote: bytes, *, recursive: bool) -> tuple[bytes, list[str]]:
    """Aggregate the four original signatures, check the proof, and give it with its claims."""
    # Two offsets surround the 128 bytes of attestation data.
    indices, proof = struct.unpack_from("<I128xI", vote)
    attesters = struct.unpack("<4Q", vote[indices:proof])
    assert attesters == (2, 9, 25, 43)
    assert len(vote) - proof == 4 * 2264
    # The validators offset follows the fixed header, two vectors of 64 roots and one offset.
    (registry,) = struct.unpack_from("<I", state, 176 + 2 * 64 * 32 + 4)
    signed = message(state, vote[4:132])
    inputs: list[tuple[bytes, bytes, bytes]] = []
    for n, index in enumerate(attesters):
        # Each 153-byte validator begins with a 40-byte leanXMSS key and a 40-byte VRF root.
        start = registry + index * 153
        key = state[start : start + 40]
        signature = vote[proof + n * 2264 : proof + (n + 1) * 2264]
        assert int.from_bytes(signature[:4], "big") == 1
        pq.xmss_verify(key, signed, signature)
        inputs.append((key, signed, signature))
    aggregate = pq.aggregate(xmss=inputs)
    if recursive:
        aggregate = pq.aggregate(children=[aggregate])
    encoded = aggregate.to_bytes()
    claims = [(key, msg) for key, msg, _ in inputs]
    pq.Aggregate.from_bytes(encoded, claims)
    lines = [
        f"{index} {key.hex()} {msg.hex()}"
        for index, (key, msg) in zip(attesters, claims, strict=True)
    ]
    return encoded, lines


def main(case: Path) -> None:
    """Write one direct proof, one proof of a child aggregate, and the claims of both."""
    assert pq.PROTOCOL_VERSION == 12
    pq.setup(threads=2)
    state = snappy.decompress((case / "pre.ssz_snappy").read_bytes())
    slashing = snappy.decompress((case / "attester_slashing.ssz_snappy").read_bytes())
    first, second = struct.unpack_from("<II", slashing)
    claims = [
        "# The claims of each proof: its name, the validator index, the leanXMSS key and the"
        " signed message, in hex."
    ]
    for name, vote, recursive in (
        ("first", slashing[first:second], False),
        ("second", slashing[second:], True),
    ):
        encoded, lines = prove(state, vote, recursive=recursive)
        (HERE / f"{name}.bin").write_bytes(encoded)
        claims.extend(f"{name} {line}" for line in lines)
    (HERE / "claims.txt").write_text("\n".join(claims) + "\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
