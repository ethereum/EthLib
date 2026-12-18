# leanVM proofs of a surround vote

The minimal PQ case `basic_surround` of the consensus-specs `pq` branch gives two indexed attestations by validators 2, 9, 25 and 43.
The first vote goes from epoch 0 to 2 and the second from epoch 1 to 1.
Each proof field in that case holds four leanXMSS signatures end to end.

The generator reads those signatures and the public keys of the pre-state.
It computes each attestation's signing root from the data and the attester domain, then appends eight zero bytes.
It verifies all eight signatures and uses leanVM to prove both sets of claims.

- `first.bin` proves the four signatures on the first message directly.
- `second.bin` proves a child aggregate of the four signatures on the second message.
  This proof has a nonzero deferred bytecode claim.
- `claims.txt` lists the proof name and validator index alongside each claim, a 40-byte key and a 40-byte message.

The reference state includes fields that the PQ state of EthLib omits.
The [test](../../../bindings/python/tests/consensus/test_leanvm_aggregate.py) supplies just the proofs and claims to the Python verifier.
Each proof must pass for its own claims and fail for the other vote.
The verifier must also reject a missing claim or a change to a key, message or proof.

## Signing leaves

The [reference test helper](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/tests/core/pyspec/eth_consensus_specs/test/helpers/signatures.py#L4-L15) signs every test message at leaf 1.
This is a test convention.
A real signer must never use a leaf for two different messages.

The generator reads the [four-byte leaf index](https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanXmss.lean#L63-L71) in big-endian order from each original signature.
Both targets use the same four keys and different messages, and all eight leaf indices are 1.
Both proofs pass because [protocol 12 claims](https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/doc/leanvm/body/10-ethereum.tex#L6-L10) omit the index.
The proofs alone cannot establish the [leaf rule of draft EIP-8530](../../../README.md#pq-signature-checks-in-python).

## Sources

The [surround vote](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/tests/core/pyspec/eth_consensus_specs/test/phase0/block_processing/test_process_attester_slashing.py#L121-L137) comes from the `pq` branch of ethereum/consensus-specs at `4aa9b2e5dcb4062f6314ec48a780c80ff5673287`.
The [leanVM bindings](https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/bindings/python/README.md#aggregate) at `9e2be15fa108cebd2b374f20e7e5955af6cacdbf` produced and verified the proofs.

In that consensus-specs checkout, follow the [PQ vector instructions](../../consensus/pq/README.md) to install py-lean-pq 0.25.0 and regenerate the public keys.
Then generate just the surround vote in an empty directory `$OUT`.

```sh
T=tests/core/pyspec/eth_consensus_specs/test
uv run pytest --fork=pq --preset=minimal --reftests --reftests-output="$OUT" \
  -k basic_surround "$T/phase0/block_processing/test_process_attester_slashing.py"
```

Run these commands in this directory to reproduce the files and check their digests.

```sh
uv run --no-project --python 3.12 --with python-snappy==0.7.3 \
  --with py-lean-pq==0.25.0 python -I generate.py \
  "$OUT/minimal/pq/operations/attester_slashing/pyspec_tests/basic_surround"
shasum -a 256 -c SHA256SUMS
```
