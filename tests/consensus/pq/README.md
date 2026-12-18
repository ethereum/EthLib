# The PQ fork

These vectors check the containers of the PQ fork of the beacon chain, for the minimal and the mainnet presets.
No release of consensus-specs holds PQ cases yet, so they were generated from the `pq` branch.

Each directory `<preset>/pq/` holds the static SSZ cases of the containers that EthLib decodes at PQ.

## Why only static SSZ cases

The pinned `pq` branch adds two lists to the beacon state and two lists to the execution requests.
They come from a proposal that ACDC 190 declined for Hegotá on 2026-10-29, and ACDE 251 made that final on 2026-12-17.
So EthLib does not hold them.

Every case that carries a PQ state, a block body or execution requests encodes those lists, so EthLib cannot decode it.
That covers the upgrade, operation, epoch, block, slot, rewards, gossip and fork choice cases.
These vectors keep only the static SSZ cases of containers that hold none of these lists.

## The minimal preset

The directory `minimal/pq/ssz_static/` holds 360 cases.

- It holds the first case of each of the 7 suites of 48 containers of PQ, 336 cases.
  Each one keeps the files `manifest.yaml`, `serialized.ssz_snappy`, `roots.yaml` and `value.yaml`.
- It also holds every case of the suite `ssz_limit` for the 7 containers that have one, 24 cases.
  The suite fills each of 12 lists to its limit, and one element past it, with default elements.
  Each case keeps `manifest.yaml`, `serialized.ssz_snappy` and `meta.yaml`, which says whether it is valid.
  A case at the limit also keeps `roots.yaml`.
  The generator writes no `value.yaml` for this suite, because the elements are defaults.

The selection omits these cases.

- The state, block body and execution requests include the two lists that EthLib omits.
  The selection also leaves out containers that include any of these types and the four types of records in the lists.
- The selection omits both kinds of Heze registration request.
  Both implementations give a validator 80 bytes of PQ data and a builder 40.
  The [reference request](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/specs/heze/beacon-chain.md#validatorpqregistrationrequest) takes 148 bytes for a validator.
  EthLib includes the two-byte sweep threshold of [EIP-8483](../heze_pq_registration/README.md).
- Each of the seven other static SSZ suites keeps only its first case for each container.
- The bindings decode only containers, so the selection omits `ssz_limit` for bare list types such as `Attestations`.

## The mainnet preset

The directory `mainnet/pq/ssz_static/` holds the first random case of each of the 48 containers, 48 cases.
As for the other forks in `tests/consensus/ssz_static/`, it keeps no case of `ssz_limit`.

## The test

`bindings/python/tests/consensus/test_pq_vectors.py` runs each case.

- A static SSZ case must decode to the root of `roots.yaml` and encode back to the same bytes.
- A case past a limit must fail to decode with the limit and the count one above it.
- No case names a container that PQ drops, and the bindings reject each such container at PQ.

## How the cases were produced

The cases come from the reference tests of `ethereum/consensus-specs`, branch `pq`, at commit `4aa9b2e5dcb4062f6314ec48a780c80ff5673287`.
That commit pins py-lean-pq 0.24.0b1 and includes public keys in the order root then parameter.
The [Hegotá devnet-1 profile](https://notes.ethereum.org/@ethpandaops/hegota-devnet-1) uses py-lean-pq 0.25.0.
It puts the parameter before the root and writes the leaf index in big-endian order.
The commands below regenerate the upstream test keys at the same seeds before the tests sign.
The result is a local regeneration with that single dependency change, with 40-byte keys and 2,264-byte signatures.

Use the reference generators under `test/` in a checkout of that commit, with `$OUT` an empty directory.
Three utility tests outside this directory still use the earlier bytes in `utils/xmss_kat.json`.
They fail with 0.25.0 and supply no cases to this suite.

```bash
uv add "py-lean-pq==0.25.0"
make build
uv run python scripts/gen_xmss_pubkeys.py
uv run pytest -n 8 --fork=pq --preset=minimal --reftests --reftests-output="$OUT" \
  tests/core/pyspec/eth_consensus_specs/test
```

The mainnet cases come from the static SSZ tests:

```bash
T=tests/core/pyspec/eth_consensus_specs/test
uv run pytest -n 6 --fork=pq --preset=mainnet --reftests --reftests-output="$OUT" \
  $(ls -d $T/*/ssz_static)
```

Then copy the cases that the two sections above keep, under the same paths.
Keep the `# Source:` line of `SHA256SUMS` and list the SHA-256 digest of every file under `minimal/` and `mainnet/` in path order.
