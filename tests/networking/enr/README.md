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
Before it writes, it runs two checks.
Its Keccak-256 must give each byte-aligned digest of `ShortMsgKAT_256.txt` of the Keccak team, vendored in `bindings/python/tests/keccak/kat`.
Its helpers must rebuild the record and the node ID of the EIP's test vector byte for byte.
Each signature covers `keccak256([seq, k, v, ...])` with the items exactly as the record writes them.
So a record whose only fault is its encoding still carries a signature of its key.

## Fields

`cases.json` lists the cases.
Each case gives its `name`, a one-line `description` and the `record` in hex.
Then it gives the result of each check, in order, with `null` for a check that is not reached:

- `decodes`: whether the bytes are a node record, by §Specification and §RLP Encoding.
- `seq`: the sequence number of a record that decodes, which can pass `2^53`.
- `verifies`: whether the record is a valid record of the "v4" scheme, by §"v4" Identity Scheme.
- `node_id`: the node ID, `keccak256(x || y)` of the `secp256k1` key, or `null` when the record is not of the "v4" scheme or has no compressed point of the curve.
- `endpoints`: the IPv4 and IPv6 address of the record, each with its TCP and UDP port, or `null` when an entry is malformed.
  "If no `tcp6` / `udp6` port is provided, the `tcp` / `udp` port applies to both IP addresses."
- `reason`: the first check that fails, or `null`.
  For a record that decodes, `null` in `node_id` or `endpoints` means that this check refuses it.
- `basis`: `eip` when the EIP's text decides the verdict, and `reading` when EthLib reads it from a rule that the EIP leaves open.

## Reasons

- `signature_length`: the "v4" signature is 64 bytes, `r || s`.
- `signature`: the 64 bytes are no signature of the content by the key, as for `s = 0`, `r = n` (out of `[1, n - 1]`, SEC 1, §4.1.4), or a `seq` that was not signed.
- `unknown_scheme`: the `id` of the record names a scheme other than "v4".
- `public_key`: the record has a `secp256k1` pair, and its value is a compressed point of the curve, 33 bytes.
- `missing_id`: every record has the key `id`.
- `trailing_bytes`: a record is one RLP list, with nothing after it.
- `unsorted_keys`, `repeated_key` and `missing_value`: the pairs are sorted by key, each key is present once, and each key has a value.
- `invalid_seq`: `seq` is a 64-bit unsigned integer.
- `too_large`: the maximum encoded size is 300 bytes.
- `not_canonical_rlp`: a value is not canonical RLP.
- `port`: the record verifies, but a port above 16 bits is no port.

## Readings

Five verdicts are EthLib's reading of a rule that the EIP leaves open:

- `signature_high_s`: the EIP asks only that the key made the signature, so EthLib accepts `s` replaced by `n - s`.
  A verifier with the low-s rule of EIP-2 refuses that record.

- `size_301_bytes`: the EIP says that implementations should reject a larger record, and EthLib does.
- `seq_leading_zero`: RLP writes an integer without leading zeros (Yellow Paper, Appendix B), so EthLib refuses such a `seq`.
- `value_not_canonical_rlp`: EthLib reads the whole record as canonical RLP, values included, and the EIP says nothing about values.
- `port_3_bytes`: a port has 16 bits (RFC 768 for UDP, RFC 793 for TCP), and the EIP says only "big endian integer".

`bindings/python/tests/enr/test_negative_vectors.py` checks EthLib against each verdict, and checks each reason against the record.

`SHA256SUMS` pins each file.
