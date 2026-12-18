# The PQ registration requests of Heze

These vectors check `process_validator_pq_registration_request` and `process_builder_pq_registration_request` of Heze, for the minimal preset.

`minimal/heze/operations/validator_pq_registration_request/pyspec_tests/` holds 52 cases.
`minimal/heze/operations/builder_pq_registration_request/pyspec_tests/` holds 12 cases.
Each case gives a Heze state, one request, and the state after it.
A request that fails one of its conditions changes nothing, so every case has a post state.

A validator request holds 80 bytes of PQ data and a sweep threshold, and a builder request 40 bytes of PQ data.
Each registration records the slot of its latest write, and a validator registration also records its target and its sweep threshold.

In 22 validator cases the first 32 bytes of the PQ data are zero, so the request is a consolidation.
`bindings/python/tests/consensus/test_heze_pq_registration.py` runs every case.

The directory `operations/` keeps one case of each other handler at Heze, and this directory keeps every case of these two.
The static SSZ cases of the Heze containers that hold PQ registrations are in `tests/consensus/ssz_static/`.

## Source

The cases are copied byte for byte from `minimal.tar.gz` of the release `v1.7.0` of `ethereum/consensus-specs`, at commit `2c9db45badf116acf6b96fb256cdeb47c04a9b1a`.
Each case keeps its path below `tests/` in the archive.

`SHA256SUMS` keeps its `# Source:` line, and lists the sha256 of every file under `minimal/`.
