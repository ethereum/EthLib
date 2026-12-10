# The validator PQ registration requests of Heze

These vectors check `process_validator_pq_registration_request` of Heze, for the minimal preset.
No release of consensus-specs holds them yet, so they were generated from its master branch.

`minimal/heze/operations/validator_pq_registration_request/pyspec_tests/` holds 18 cases.
Each case gives a Heze state, one request, and the state after it.
A request that fails one of its conditions changes nothing, so every case has a post state.

The case `process_validator_pq_registration_request__overwrites_second_part` pins [pull request 5956](https://github.com/ethereum/consensus-specs/pull/5956).
A validator sends again the first 32 bytes of PQ data that it registered, with a new second half.
The request is valid, and the registration takes the new data.
`process_validator_pq_registration_request__first_part_already_registered` pins the other side.
There the first 32 bytes are registered by another validator, and the request changes nothing.

The case `process_validator_pq_registration_request__eth1_withdrawal_credentials` pins the credential check.
A validator whose credentials have the prefix `0x01` cannot register, and the request changes nothing.

`bindings/python/tests/consensus/test_heze_pq_registration.py` runs each case.

## How the cases were produced

The cases come from the reference tests of `ethereum/consensus-specs`, branch `master`, at commit `5b3e787519c0e1a6a09219bd3c4d47bd75874547`, the merge of pull request 5956.
At that commit, `process_validator_pq_registration_request` is the same as on the branch `pq` at `901d0903e`, the one EthLib follows.

In a checkout of that commit, with `$OUT` an empty directory:

```bash
make build
uv run pytest --fork=heze --preset=minimal --reftests --reftests-output="$OUT" \
  tests/core/pyspec/eth_consensus_specs/test/heze/block_processing/test_process_validator_pq_registration_request.py
```

Then copy the `minimal` directory of `$OUT` here.
Two runs give the same bytes.
Then rebuild `SHA256SUMS`: keep its `# Source:` line, and list the sha256 of every file under `minimal/`.
