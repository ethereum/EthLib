# Test format: BLS batch verification

Verify several signature sets, each a public key, a message and a signature, in one batch.

The cases come from the `bls12-381-tests` archive pinned in `tests/sources.toml`.

## Test case format

The test data is declared in a `data.yaml` file:

```yaml
input:
  pubkeys: List[BLS Pubkey] -- the public key of each set
  messages: List[bytes32] -- the message of each set
  signatures: List[BLS Signature] -- the signature of each set
output: bool  --  true (VALID) or false (INVALID)
```

- `BLS Pubkey` here is encoded as a string: hexadecimal encoding of 48 bytes (96
  nibbles), prefixed with `0x`.
- `BLS Signature` here is encoded as a string: hexadecimal encoding of 96 bytes
  (192 nibbles), prefixed with `0x`.

All byte(s) fields are encoded as strings, hexadecimal encoding, prefixed with
`0x`.

## Condition

The `batch_verify` handler should verify the sets in the `input` with random scalars, and the result should match the expected `output` for every draw.
The cases give no scalars: the test draws them.
