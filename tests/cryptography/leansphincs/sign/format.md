# Test format: leanSPHINCS signing

A signature of a 32-byte message under a secret key, made by leanVM's signer.

## Test case format

```yaml
input:
  seed: Bytes32 -- the secret key SK.seed
  message: Bytes32 -- the message
output:
  public_key: Bytes32 -- the public key of the secret key, PK.seed then PK.root
  signature: Bytes7740 -- the signature of the message
```

All bytes are hex strings prefixed with `0x`.

## Source

`generate.py` wrote the case with `py-lean-pq` 0.22.0, leanVM's Python bindings to its `lean_sphincs` crate.
The bindings were built from `bindings/python` of `leanEthereum/leanVM` at commit `7784c66c30b7dd8e06423058190a7cb4f73511ef`, the commit that `lakefile.lean` pins.
The script verifies the signature with the same bindings before it writes the case.

To write the case again, build the wheel with `maturin build --release` in that directory, then run the script with it:

```sh
uv run --no-project --with <wheel> python generate.py <message>
```

The signer is deterministic, so the same seed and message give the same signature.

## Cases

`sign_frame_signature_hash` signs the signature hash of the frame transaction of `bindings/python/tests/rpc/test_proof_frames.py`.
That test checks the hash, and runs the signature as the proof of a leanSPHINCS proof frame.
A change to the transaction needs a new case: the message is the new hash, given to `generate.py` as hex.
