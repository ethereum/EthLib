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

The generators also write cases that these vectors leave out:

- the static SSZ cases of `BeaconState`, `BeaconBlockBody`, `ExecutionRequests` and the four containers of those lists;
- the cases whose Heze state or PQ execution requests hold PQ registrations.
  The source gives that PQ data 72 bytes for a validator and 36 for a builder.
  EthLib gives it the 80 and 40 bytes of EIP-8483, so it does not decode these cases;
- every static SSZ case after the first of each of the 7 other suites;
- the cases of `ssz_limit` for bare list types, such as `Attestations`, since the bindings decode only containers.

## The mainnet preset

The directory `mainnet/pq/ssz_static/` holds the first random case of each of the 48 containers, 48 cases.
As for the other forks in `tests/consensus/ssz_static/`, it keeps no case of `ssz_limit`.

## The test

`bindings/python/tests/consensus/test_pq_vectors.py` runs each case.

- A static SSZ case must decode to the root of `roots.yaml` and encode back to the same bytes.
- A case past a limit must fail to decode with the limit and the count one above it.
- No case names a container that PQ drops, and the bindings reject each such container at PQ.

## How the cases were produced

The cases come from the reference tests of `ethereum/consensus-specs`, branch `pq`, at commit `ba67f6b06e2bfd082f0b70688c47b55c01b75a63`.
That commit signs with py-lean-pq 0.23.0b3, the 144-bit leanXMSS: 36-byte keys and 1,894-byte signatures.

In a checkout of that commit, with `$OUT` an empty directory, the minimal cases come from every test:

```bash
make build
uv run pytest -n 8 --fork=pq --preset=minimal --reftests --reftests-output="$OUT" \
  tests/core/pyspec/eth_consensus_specs
```

The mainnet cases come from the static SSZ tests:

```bash
T=tests/core/pyspec/eth_consensus_specs/test
uv run pytest -n 6 --fork=pq --preset=mainnet --reftests --reftests-output="$OUT" \
  $(ls -d $T/*/ssz_static)
```

Then copy the cases that the two sections above keep, under the same paths.
Two runs give the same bytes for these cases.
Then rebuild `SHA256SUMS`: keep its `# Source:` line, and list the sha256 of every file under `minimal/` and `mainnet/`.
