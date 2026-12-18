# Test format: leanSPHINCS signing

A signature of a 40-byte message under a secret key, made by lean-sphincs's Python reference.

## Test case format

```yaml
input:
  seed: Bytes32 -- the secret seed of the key, for the standard profile
  message: Bytes40 -- the message
output:
  public_key: Bytes40 -- the public key of the secret key, PK.seed then PK.root
  signature: Bytes6772 -- the signature of the message
```

All bytes are hex strings prefixed with `0x`.

## Source

`generate.py` wrote the case with `evm/sphincs.py` of `ethereum/lean-sphincs` at commit `27c690a43fef4df2077002ab50bbbd0fd5c79f49`.
The script verifies the signature with the same file before it writes the case.

To write the case again, run the script with the `evm` directory of that commit and the message in hex:

```sh
python3 generate.py <lean-sphincs>/evm <message>
```

The signer is deterministic, so the same seed and message give the same signature.

## Cases

`sign_frame_signature_hash` signs the 40-byte signature hash of the frame transaction of `bindings/python/tests/rpc/test_proof_frames.py`.
That test checks the hash, and runs a leanSPHINCS proof frame with the public key in its claim and the signature as its proof.
A change to the transaction needs a new case: the message is the new hash, given to `generate.py` as hex.
