# The PQ registration requests of Heze

These vectors check `process_validator_pq_registration_request` and `process_builder_pq_registration_request` of Heze, for the minimal preset.
No release of consensus-specs holds them yet, so they were generated from its `master` branch.

`minimal/heze/operations/validator_pq_registration_request/pyspec_tests/` holds 52 cases.
`minimal/heze/operations/builder_pq_registration_request/pyspec_tests/` holds 12 cases.
Each case gives a Heze state, one request, and the state after it.
A request that fails one of its conditions changes nothing, so every case has a post state.

A validator request holds 80 bytes of PQ data and a sweep threshold, and a builder request 40 bytes of PQ data.
Each registration records the slot of its latest write, and a validator registration also records its target and its sweep threshold.

In 22 validator cases the first 32 bytes of the PQ data are zero, so the request is a consolidation.
EthLib does not apply consolidation requests yet, so `bindings/python/tests/consensus/test_heze_pq_registration.py` skips those cases and runs every other case.

`<preset>/heze/ssz_static/` holds static SSZ cases of the 12 Heze containers that hold PQ registrations.
The release that `tests/consensus/ssz_static/` copies gives these containers the earlier layout of the PQ data.
The directory keeps the cases that `tests/consensus/ssz_static/` keeps for the other containers.
That is the first case of each suite for the minimal preset, every case of `ssz_limit`, and the first random case for mainnet.
`bindings/python/tests/consensus/test_ssz_static.py` runs them with the cases of the release.

## How the cases were produced

The cases come from the reference tests of `ethereum/consensus-specs`, branch `master`, at commit `ce7e716e50f4337cd40038257d9517ed2bd9b950`.

In a checkout of that commit, with `$OUT` an empty directory:

```bash
make build
uv run pytest --fork=heze --preset=minimal --reftests --reftests-output="$OUT" \
  tests/core/pyspec/eth_consensus_specs/test/heze/block_processing/test_process_validator_pq_registration_request.py \
  tests/core/pyspec/eth_consensus_specs/test/heze/block_processing/test_process_builder_pq_registration_request.py
```

The static SSZ cases come from the same commit, for each preset:

```bash
uv run pytest --fork=heze --preset=minimal --reftests --reftests-output="$OUT" \
  tests/core/pyspec/eth_consensus_specs/test/phase0/ssz_static/test_ssz_static.py \
  -k 'ValidatorPQRegistration or BuilderPQRegistration or ExecutionRequests or SignedBeaconBlock or NewPayloadRequest or ExecutionPayloadEnvelope or BeaconState or BeaconBlock'
```

Then copy the cases that the sections above keep, under the same paths.
Two runs give the same bytes.
Then rebuild `SHA256SUMS`: keep its `# Source:` line, and list the sha256 of every file under `minimal/` and `mainnet/`.
