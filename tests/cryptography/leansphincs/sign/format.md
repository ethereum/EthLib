# Test format: leanSPHINCS signing

A signature of a 36-byte message under a secret key, made by lean-sphincs's Python reference.

## Test case format

```yaml
input:
  seed: Bytes32 -- the secret seed of the key, for the standard profile
  message: Bytes36 -- the message
output:
  public_key: Bytes36 -- the public key of the secret key, PK.seed then PK.root
  signature: Bytes5646 -- the signature of the message
```

All bytes are hex strings prefixed with `0x`.

## Source

`generate.py` wrote the case with `evm/sphincs.py` of `ethereum/lean-sphincs` at commit `e03316dff00781c6e11a9ddaba15d3f6b63a87d5`.
The script verifies the signature with the same file before it writes the case.

To write the case again, run the script with the `evm` directory of that commit and the message in hex:

```sh
python3 generate.py <lean-sphincs>/evm <message>
```

The signer is deterministic, so the same seed and message give the same signature.

## Cases

`sign_frame_signature_hash` signs the signature hash of the frame transaction of `bindings/python/tests/rpc/test_proof_frames.py`, then four zero bytes.
That test checks the hash, and runs the public key and the signature as the proof of a leanSPHINCS proof frame.
A change to the transaction needs a new case: the message is the new hash and four zero bytes, given to `generate.py` as hex.
