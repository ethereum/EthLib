# leanVM proofs of a surround vote

The minimal PQ case [basic_surround](../../consensus/pq/minimal/pq/operations/attester_slashing/pyspec_tests/basic_surround) gives two indexed attestations by validators 2, 9, 25 and 43.
The first vote goes from epoch 0 to 2 and the second from epoch 1 to 1.
Each proof field in that case holds four leanXMSS signatures end to end.

The generator reads those signatures and the public keys of the pre-state.
It computes each attestation's signing root from the data and the attester domain, then appends four zero bytes.
It verifies all eight signatures and uses leanVM to prove both sets of claims.

- `first.bin` proves the four signatures on the first message directly.
- `second.bin` proves a child aggregate of the four signatures on the second message.
  This proof has a nonzero deferred bytecode claim.

The [test](../../../bindings/python/tests/consensus/test_leanvm_aggregate.py) replaces only the two proof fields and adjusts the offset of the second attestation.
The original post-state must still match byte for byte.
Changes to a key, a message or a proof must invalidate the corresponding attestation.

## Signing leaves

The [reference test helper](https://github.com/ethereum/consensus-specs/blob/ba67f6b06e2bfd082f0b70688c47b55c01b75a63/tests/core/pyspec/eth_consensus_specs/test/helpers/signatures.py#L4-L15) signs every test message at leaf 1.
This is a test convention. A real signer must never use a leaf for two different messages.

The regression reads the [four-byte leaf index](https://github.com/leanEthereum/leanVM/blob/549c90a78fec7eb4a74efc0d5b986fc7f69eac06/formal/Statement/LeanXmss.lean#L119-L145) from each original signature.
It verifies all eight signatures against the keys and messages that Lean sends to the real verifier.
The four keys are the same for targets 2 and 1, the messages differ and all eight indices are 1.
Both proofs pass because [protocol 6 claims](https://github.com/leanEthereum/leanVM/blob/549c90a78fec7eb4a74efc0d5b986fc7f69eac06/doc/leanvm/body/10-ethereum.tex#L6-L10) omit the index.
The proofs alone cannot establish the [leaf restriction in draft EIP-8530](../../../README.md#pq-signature-checks-in-python).

## Sources

The [PQ vectors](../../consensus/pq/README.md) come from the `pq` branch of ethereum/consensus-specs at `ba67f6b06e2bfd082f0b70688c47b55c01b75a63`.
The [leanVM bindings](https://github.com/leanEthereum/leanVM/blob/549c90a78fec7eb4a74efc0d5b986fc7f69eac06/bindings/python/README.md#aggregate) at `549c90a78fec7eb4a74efc0d5b986fc7f69eac06` produced and verified the proofs.

Run these commands in this directory to reproduce the files and check their digests.

```sh
uv run --no-project --python 3.12 --with python-snappy==0.7.3 \
  --with py-lean-pq==0.23.0 python -I generate.py
shasum -a 256 -c SHA256SUMS
```
