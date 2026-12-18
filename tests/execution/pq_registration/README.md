# The contracts of EIP-8483 at hegota-devnet-1

The runtime code of the two PQ registration contracts of EIP-8483 and of the leanXMSS verifier they call, and one signed proof of possession.

- Repository: [`ethereum/sys-asm`](https://github.com/ethereum/sys-asm)
- Commit: `38c6ece09e771256d8b7d6bef545c100f5d2a792`
- Licence: MIT

The files under `pq_validator_registrations/`, `pq_builder_registrations/` and `lean-xmss/` are copies of `bytecode/pq_validator_registrations/main.hex`, `bytecode/pq_builder_registrations/main.hex` and `bytecode/lean-xmss/leanxmss.hex` at that commit.
The verifier is the one of `ethereum/lean-xmss` at the commit that `bytecode/lean-xmss/COMMIT` records.

EIP-8483 still gives an older code; [EIPs#12962](https://github.com/ethereum/EIPs/pull/12962), still open, would give this one.

`proof_of_possession.json` holds the request of the test `testRealVerifierSmoke` of `test/PQRegistration.t.sol`, a leanXMSS signature at leaf `0x04030201` for chain 31337:

- `chain_id`: the chain of the signed message;
- `bls_pubkey`, `xmss_pubkey`: the BLS key and the 40-byte leanXMSS key that the signature binds;
- `extra_pq_data`, `sweep_threshold`: the other 40 bytes of PQ data and the sweep threshold of a validator registration, which the signature does not cover;
- `signature`: the 2264-byte signature.

`extract.py` wrote it from the test file, and writes the same bytes again:

```text
python -I extract.py sys-asm/test/PQRegistration.t.sol proof_of_possession.json
```

The test `bindings/python/tests/blocks/test_pq_registration_predeploys.py` reads these files and never rewrites them.
`SHA256SUMS` pins them.
