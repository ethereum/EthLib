# The PQ fork

These vectors check the PQ fork of the beacon chain, for the minimal and the mainnet presets.
No release of consensus-specs holds PQ cases yet, so they were generated from the `pq` branch.

The generators of that branch run each test that applies to PQ, not only the tests of PQ.
So the cases also come from the tests of earlier forks that run at every later fork.
Each directory `<preset>/pq/` holds one subdirectory per runner and handler, as the generators write them.

## The minimal preset

The directory `minimal/pq/` holds 1,761 cases.

- `fork/fork/` holds 16 upgrade cases.
  Each one gives a Heze state and the PQ state that the upgrade makes from it.
  The cases cover validators and builders with and without registered leanXMSS keys, slashed and exiting validators, pending deposits, and keys derived from a BLS key.
- `transition/core/` holds 3 transition cases with the PQ fork at epoch 2.
  Each one starts from a Heze state at genesis and runs 16 blocks.
  Blocks 0 to 14 are Heze blocks, and block 14, at slot 15, is the last one before the fork.
  The payload of block 14 is delivered, so block 15, the first PQ block, has a full parent.
  Block 15 carries the execution requests that the bid of block 14 commits to.
  Two cases give the state after block 15.
  In the third, block 15 adds a voluntary exit to the requests of that parent.
  The parent comes before the fork, and its requests have the Heze form, which has no voluntary exits.
  So block 15 is invalid, and the case has no post state.
- `operations/` holds 433 cases of 16 block operations.
  Each case gives a PQ state, one operation, and the state after it, or no post state when the operation is invalid.
- `epoch_processing/` holds 174 cases of 18 steps of the epoch transition.
  Each case gives the state before the step and the state after it.
  In 169 of them, the files `pre_epoch` and `post_epoch` also give the states before and after the whole epoch transition.
  One case has `pre_epoch` without `post_epoch`, because its step aborts.
- `sanity/blocks/` holds 65 block cases, `random/random/` 16 and `finality/finality/` 5.
  Each one gives a PQ state, some blocks, and the state after them, or no post state when a block is invalid.
- `sanity/slots/` holds 17 cases.
  Each one gives a PQ state, a count of slots, and the state after them.
- `rewards/` holds 46 cases.
  Each one gives a PQ state and the rewards and penalties of each kind of deltas.
- `networking/` holds 263 gossip cases of the 11 topics of PQ.
  Each one gives a store, some messages, and the outcome and reason that gossip validation gives each.
- `fork_choice/` holds 82 cases of 13 handlers, and `fast_confirmation/` 157 cases of 10 suites.
  Each one gives an anchor state and block, then steps on one store, and checks of the store after some of them.
- `ssz_static/` holds the first case of each of the 7 suites of each of the 62 containers of PQ, 434 cases.
  Each one keeps the files `manifest.yaml`, `serialized.ssz_snappy`, `roots.yaml` and `value.yaml`.
- `ssz_static/` also holds every case of the suite `ssz_limit` for the 10 containers that have one, 50 cases.
  The suite fills each of 25 lists to its limit, and one element past it, with default elements.
  Each case keeps `manifest.yaml`, `serialized.ssz_snappy` and `meta.yaml`, which says whether it is valid.
  A case at the limit also keeps `roots.yaml`.
  The generator writes no `value.yaml` for this suite, because the elements are defaults.

The generators also write cases that these vectors leave out:

- the custody cases, which are those of Fulu byte for byte and live in `tests/consensus/networking/`;
- every static SSZ case after the first of each of the 7 other suites;
- the cases of `ssz_limit` for bare list types, such as `Attestations`, since the bindings decode only containers.
  Each of those lists is a field of a container whose cases the directory keeps.
  The exception is `Deposits`, which no container of PQ holds.

## The mainnet preset

The directory `mainnet/pq/` holds a slice of the mainnet cases, 107 in all.
The tests of the source mark no case of these runners as mainnet only.
So the slice keeps, for each runner and handler above, the first case in name order that has a post state.
The rewards and gossip cases have no post state, so the slice keeps the first case of each of their handlers.
That gives 45 cases, one for each handler.
The generators write the static SSZ cases of the mainnet preset in the random suite and in `ssz_limit`.
The slice keeps the first random case of each of the 62 containers.
As for the other forks in `tests/consensus/ssz_static/`, it keeps no case of `ssz_limit`.

The full mainnet set of these runners takes more than 300 MB, most of it in the states of the static SSZ, epoch and operation cases.
The same commands below write it, and the selection rule picks a larger slice when one is needed.

## The test

`bindings/python/tests/consensus/test_pq_vectors.py` runs each case.

- A case with a post state must give that state.
- A case without a post state must fail.
  Its error must map to an exception that the test of the source catches, as `rejections.py` gives it.
  A table checks some of these failures to the message.
- An epoch case with `pre_epoch` runs the whole epoch transition from it, and must give `post_epoch`, or fail when that file is missing.
- A static SSZ case must decode to the root of `roots.yaml` and encode back to the same bytes.
  A case past a limit must fail to decode with the limit and the count one above it.

The checks of the bindings verify BLS signatures, and from PQ leanXMSS signatures with leanVM's verification.
So the test runs each case with the checks that its meta file asks for, the PQ blocks of the transition cases included.
Each block case that runs with the checks on is run again with a byte of the signature of its first block flipped.
The bindings must then reject that block.

The source proves no signature with a STARK.
Its tests use a stand-in, `tests/core/pyspec/eth_consensus_specs/utils/stark.py`: a proof is the signature of each key of each statement, end to end.
The aggregate check of the bindings requires a leanVM proof, so it rejects these concatenations.
So the test runs the operation, block, fork choice and gossip cases with that stand-in in place of the check of proofs, through the exports of `bindings/python/tests/consensus/pyspec_stark.py`.
The stand-in is no STARK, and no function of the package uses it.
Its exports are in a module of the extension that only a build with `ETHLIB_TEST_EXPORTS=1` holds, as in CI; no release wheel holds it.
Without that module, the runner skips each case that reaches a concatenated proof.
On Python 3.11 and later, the public functions run the 3 gossip and 7 attester slashing cases whose proof is invalid.
These runs need no test exports.
leanVM rejects the first concatenation, so these runs never reach the second proof.
[Real aggregate proofs](../../cryptography/leanvm_aggregate/README.md) exercise both positions with the public verifier.

The [pinned PQ reference](https://github.com/ethereum/consensus-specs/blob/ba67f6b06e2bfd082f0b70688c47b55c01b75a63/specs/_features/pq/beacon-chain.md#L1075-L1165) accepts individual signatures at the leaf each signature carries.
Its aggregate statements contain public keys and a message.
This matches leanVM protocol 6 and leaves the [leaf rule of draft EIP-8530](../../../README.md#pq-signature-checks-in-python) unchecked.

The [basic proposer slashing](minimal/pq/operations/proposer_slashing/pyspec_tests/basic) contains two signed headers for slot 0.
The [reference test helper](https://github.com/ethereum/consensus-specs/blob/ba67f6b06e2bfd082f0b70688c47b55c01b75a63/tests/core/pyspec/eth_consensus_specs/test/helpers/signatures.py#L4-L15) signs both headers at leaf 1.
The generator reuses this leaf to speed up tests.
A validator must never sign two different messages at the same leaf.

On Python 3.11 and later, `bindings/python/tests/consensus/test_pq_vectors.py` signs the first header again at leaf 1023 instead of leaf 1.
It uses py-lean-pq 0.23.0 and the generator's [test key for proposer 63](https://github.com/ethereum/consensus-specs/blob/ba67f6b06e2bfd082f0b70688c47b55c01b75a63/tests/core/pyspec/eth_consensus_specs/test/helpers/keys.py#L15-L26).
The [key helper](https://github.com/ethereum/consensus-specs/blob/ba67f6b06e2bfd082f0b70688c47b55c01b75a63/tests/core/pyspec/eth_consensus_specs/utils/xmss.py#L14-L72) writes 64 as a 32-byte big-endian seed and limits this test key to its first 1,024 leaves.
Either signature gives the same post state.
Changing only the four-byte little-endian leaf index makes the signature fail.

## How the cases were produced

The cases come from the reference tests of `ethereum/consensus-specs`, branch `pq`, at commit `ba67f6b06e2bfd082f0b70688c47b55c01b75a63`.
That commit signs with py-lean-pq 0.23.0b3, the 144-bit leanXMSS: 36-byte keys and 1,894-byte signatures.

In a checkout of that commit, with `$OUT` an empty directory, the minimal cases come from every test:

```bash
make build
uv run pytest -n 8 --fork=pq --preset=minimal --reftests --reftests-output="$OUT" \
  tests/core/pyspec/eth_consensus_specs
```

The mainnet cases come from the tests of the runners above:

```bash
T=tests/core/pyspec/eth_consensus_specs/test
uv run pytest -n 6 --fork=pq --preset=mainnet --reftests --reftests-output="$OUT" \
  $(ls -d $T/*/{block_processing,epoch_processing,sanity,random,finality,fork,transition,rewards,ssz_static,networking})
```

Then copy the cases that the two sections above keep, under the same paths.
Two runs give the same bytes for these cases.
Then rebuild `SHA256SUMS`: keep its `# Source:` line, and list the sha256 of every file under `minimal/` and `mainnet/`.
