# Headers of mainnet with their proofs

Each `<number>.yaml` holds the header of mainnet block `<number>` with its proof, as the Portal network serves it.
Its `content_value` is the SSZ of a header with proof: the RLP of the header, then the SSZ of the proof.

- `1000010.yaml` and `15537393.yaml`: before the Merge, against the accumulator.
- `15537394.yaml`: the first block after the Merge, against the historical roots.
- `17034870.yaml`: the first block of Capella, against the historical summaries.
- `19426587.yaml`: the first block of Deneb, against the historical summaries.

`beacon_data/15537394/historical_batch.ssz` is the historical batch whose root the proof of block 15537394 reaches.
`beacon_data/historical_summaries_at_slot_11476992.ssz` is the list of historical summaries of mainnet at slot 11476992.

- Repository: [`ethereum/portal-spec-tests`](https://github.com/ethereum/portal-spec-tests)
- Commit: `938744a83d4f85dcdcf9bac12b798e15f2eac2b1`
- Files: `tests/mainnet/history/headers_with_proof/`, copied without change
- Licence: MIT, in `LICENSE`

The test `bindings/python/tests/history/test_header_proofs.py` checks each proof against these roots.
`SHA256SUMS` pins the files.
