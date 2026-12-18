# leanVM proofs of a surround vote

The minimal PQ case `basic_surround` of the consensus-specs `pq` branch gives two indexed attestations by validators 2, 9, 25 and 43.
The first vote goes from epoch 0 to 2 and the second from epoch 1 to 1.
Each proof field in that case holds four leanXMSS signatures end to end.

The generator reads those signatures and the public keys of the pre-state.
It computes each attestation's signing root from the data and the attester domain, then appends four zero bytes.
It verifies all eight signatures and uses leanVM to prove both sets of claims.

- `first.bin` proves the four signatures on the first message directly.
- `second.bin` proves a child aggregate of the four signatures on the second message.
  This proof has a nonzero deferred bytecode claim.
- `claims.txt` gives the claims of each proof: the validator index, the leanXMSS key and the message.

EthLib no longer decodes the states of that case, so this directory keeps the claims instead of the case.
The [test](../../../bindings/python/tests/consensus/test_leanvm_aggregate.py) checks the aggregate check of the bindings on the proofs and claims alone.
Each proof must hold for its claims, and fail for the claims of the other, for a changed key, a missing claim or changed bytes.

The reference test helper signs every test message at leaf 1, and protocol 6 claims omit the leaf index.
So the proofs alone cannot establish the [leaf rule of draft EIP-8530](../../../README.md#pq-signature-checks-in-python).

## Sources

The attester slashing case `basic_surround` comes from the reference tests of the `pq` branch of ethereum/consensus-specs at `ba67f6b06e2bfd082f0b70688c47b55c01b75a63`.
Generate it as the [PQ vectors](../../consensus/pq/README.md#how-the-cases-were-produced) say, and pass the directory of its minimal case to the generator.
The [leanVM bindings](https://github.com/leanEthereum/leanVM/blob/549c90a78fec7eb4a74efc0d5b986fc7f69eac06/bindings/python/README.md#aggregate) at `549c90a78fec7eb4a74efc0d5b986fc7f69eac06` produced and verified the proofs.

Run these commands in this directory to reproduce the files and check their digests.

```sh
uv run --no-project --python 3.12 --with python-snappy==0.7.3 \
  --with py-lean-pq==0.23.0 python -I generate.py \
  "$OUT/minimal/pq/operations/attester_slashing/pyspec_tests/basic_surround"
shasum -a 256 -c SHA256SUMS
```
