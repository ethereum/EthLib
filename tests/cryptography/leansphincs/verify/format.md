# Test format: leanSPHINCS verification

Check a signature of a 36-byte message under a public key.

## Test case format

```yaml
input:
  public_key: Bytes36 -- the public key, PK.seed then PK.root
  message: Bytes36 -- the message
  signature: Bytes5646 -- the signature
output: bool | null -- whether the signature verifies, or null when the input is rejected
```

All bytes are hex strings prefixed with `0x`.

## Condition

Inputs of any other length are rejected.

The message digest picks the FORS instance and its leaves, and the FORS openings give a FORS public key.
A signature verifies when two conditions hold.
Each layer's counter encodes what the layer signs as a codeword, and the top layer's path reaches `PK.root`.

## Source

`generate.py` wrote the cases with `evm/sphincs.py` of `ethereum/lean-sphincs` at commit `e03316dff00781c6e11a9ddaba15d3f6b63a87d5`.
That file follows the scheme of `formal/Scheme/Spec.lean` at the same commit, which EIP-8141 names.
Its verdicts are the reference's, not EthLib's.

To write the cases again, run the script with the `evm` directory of that commit:

```sh
python3 generate.py <lean-sphincs>/evm
```

## Cases

`verify_valid_known_answer` is the known answer of `formal/Tests/Spec.lean`: the standard profile, the seed `80 81 … 9f` and the message `a0 a1 … c3`.
The script signs it again, and checks that its public key is the one of that file.

Each case named `tampered` flips the low bit of the first byte of one field of that signature.
`tampered_top_last_sibling` flips the low bit of the last byte of the signature instead.
The counter is big-endian, so a `tampered` counter changes by `2^24`.

`wrong_message` and `wrong_padding` flip the first and the last byte of the message.
`wrong_pk_seed` and `wrong_root` flip the first byte of `PK.seed` and of `PK.root`.

The cases named `short` and `long` drop or add one byte, or keep only 32 bytes of the message.
