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

The case `process_validator_pq_registration_request__eth1_withdrawal_credentials` pins [pull request 5975](https://github.com/ethereum/consensus-specs/pull/5975).
A validator with credentials of prefix `0x01` registers, and the registration holds its data.

`bindings/python/tests/consensus/test_heze_pq_registration.py` runs each case.

## How the cases were produced

The cases come from the reference tests of `ethereum/consensus-specs`, branch `master`, at commit `bfc0d92d6f4e025a8c0e46269cee16bdf3ddd977`, the merge of pull request 5975.
The `pq` branch, which EthLib follows, has the same credential rule since it merged master after this commit.
It also has 72 bytes of PQ data, which come with the 144-bit leanXMSS that EthLib has not taken yet, so its cases do not decode here.

In a checkout of that commit, with `$OUT` an empty directory:

```bash
make build
uv run pytest --fork=heze --preset=minimal --reftests --reftests-output="$OUT" \
  tests/core/pyspec/eth_consensus_specs/test/heze/block_processing/test_process_validator_pq_registration_request.py
```

Then copy the `minimal` directory of `$OUT` here.
Two runs give the same bytes.
Then rebuild `SHA256SUMS`: keep its `# Source:` line, and list the sha256 of every file under `minimal/`.
