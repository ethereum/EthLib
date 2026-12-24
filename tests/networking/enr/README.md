# Negative and boundary vectors of node records

EIP-778 gives one valid node record as its test vector, and no record that an implementation must refuse.
The cases here are such records, each one change away from that test vector.
Each case keeps the private key, the pairs and the sequence number 1 of the EIP's record, unless its change is to one of them.

The source is [EIP-778](https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-778.md), at the commit that `tests/sources.toml` pins for `ethereum/EIPs`.

`generate.py` does not import EthLib, and every run writes the same file:

```bash
uv run --no-project --python 3.12 --with py-ecc==8.0.0 \
  python -I tests/networking/enr/generate.py tests/networking/enr
```

The script writes RLP and Keccak-256 itself, and signs with the deterministic ECDSA of `py-ecc` 8.0.0.
Before it writes, it checks that its helpers rebuild the record and the node ID of the EIP's test vector byte for byte.
Each signature covers `keccak256([seq, k, v, ...])` with the items exactly as the record writes them.
So a record whose only fault is its encoding still carries a signature of its key.

`cases.json` lists the cases.
Each case gives its `name`, a one-line `description`, the `record` in hex, and three verdicts:

- `decodes`: whether the bytes are a node record at all, by §RLP Encoding.
- `verifies`: for a record that decodes, whether it is a valid record of the "v4" scheme, by §"v4" Identity Scheme.
- `reason`: what the case refuses, or `null`.

The reasons are these:

- `signature_length`: the "v4" signature is 64 bytes, `r || s`.
- `public_key`: `secp256k1` is a compressed point of the curve, 33 bytes.
- `unsorted_keys` and `repeated_key`: the pairs are sorted by key, and each key is present once.
- `too_large`: a record has at most 300 bytes.
- `invalid_seq`: `seq` is a 64-bit unsigned integer, in canonical RLP.
- `not_canonical_rlp`: a value is not canonical RLP, so the record is not the canonical encoding of the EIP.
  This is EthLib's reading: the EIP does not say what happens inside a value.
- `port`: the record verifies, but a port above 16 bits is no port of an address.

Two cases have no reason and are kept for their boundary.
`signature_high_s` replaces `s` by `n - s`: the EIP asks only that the key made the signature, so the record is valid.
`size_300_bytes` has the largest size.
`ip6_udp_without_udp6` has `endpoints`: the IPv6 address and the UDP port that applies to it, since "If no `tcp6` / `udp6` port is provided, the `tcp` / `udp` port applies to both IP addresses."

`bindings/python/tests/enr/test_negative_vectors.py` checks EthLib against every verdict.

`SHA256SUMS` pins each file.
