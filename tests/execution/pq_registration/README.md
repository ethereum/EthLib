# The contracts of EIP-8483 at hegota-devnet-1

The fixtures cover both registration contracts, the leanXMSS verifier they call and the message that a validator or builder signs.
The runtime code and one signed proof of possession come from sys-asm.

- Repository: [`ethereum/sys-asm`](https://github.com/ethereum/sys-asm)
- Commit: `38c6ece09e771256d8b7d6bef545c100f5d2a792`
- Licence: MIT

The files under `pq_validator_registrations/`, `pq_builder_registrations/` and `lean-xmss/` are copies of `bytecode/pq_validator_registrations/main.hex`, `bytecode/pq_builder_registrations/main.hex` and `bytecode/lean-xmss/leanxmss.hex` at that commit.
The verifier is the one of `ethereum/lean-xmss` at the commit that `bytecode/lean-xmss/COMMIT` records.

The three files match the runtime bytecode in EIP-8483 for the [validator contract][validator], the [builder contract][builder] and the [leanXMSS verifier][verifier].

[validator]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#bytecode
[builder]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-contract-bytecode
[verifier]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#verifier-bytecode

`proof_of_possession.json` holds the request of the test `testRealVerifierSmoke` of `test/PQRegistration.t.sol`, a leanXMSS signature at leaf `0x04030201` for chain 31337:

- `chain_id`: the chain of the signed message;
- `bls_pubkey`, `xmss_pubkey`: the BLS key and the 40-byte leanXMSS key that the signature binds;
- `extra_pq_data`, `sweep_threshold`: the other 40 bytes of PQ data and the sweep threshold of a validator registration, which the signature does not cover;
- `signature`: the 2264-byte signature.

`extract.py` wrote it from the test file, and writes the same bytes again:

```text
python -I extract.py sys-asm/test/PQRegistration.t.sol proof_of_possession.json
```

## Messages for the proof of possession

`registration_messages.json` holds the 40 bytes to sign for each case.
The [validator][self] and [builder][builder-add] rules of EIP-8483 bind the same chain ID and keys.
The [contract test][calldata] hashes the domain, the 32-byte big-endian chain ID and the first 88 bytes of the request, in that order.
The other 40 bytes of validator PQ data and the two-byte sweep threshold stay outside the hash.

[self]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
[builder-add]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-pq-registration-request-contract
[calldata]: https://github.com/ethereum/sys-asm/blob/38c6ece09e771256d8b7d6bef545c100f5d2a792/test/PQRegistration.t.sol#L1041-L1049

Foundry 1.0.0 supplied both Keccak-256 hashes independently of EthLib.
To reproduce `chain_31337` in this directory, encode 31337 as 30 zero bytes followed by `7a69`.
Append eight zero bytes to the resulting digest.

```sh
domain=$(cast keccak 'leanXMSS registration proof of possession v1')
chain=$(printf '%064x' 31337)
bls=$(jq -r .bls_pubkey proof_of_possession.json)
xmss=$(jq -r .xmss_pubkey proof_of_possession.json)
digest=$(cast keccak "$domain$chain$bls$xmss")
printf '%s0000000000000000\n' "${digest#0x}"
```

Only `chain_31337` comes with a signature.
Each other case changes one field of that input.

| Case | Change |
| --- | --- |
| `chain_0` | Set the chain ID to 0. |
| `chain_1` | Set the chain ID to 1. |
| `chain_high_bit` | Set the chain ID to `2^255 + 31337`. |
| `chain_max` | Set the chain ID to `2^256 - 1`. |
| `bls` | Flip the low bit of the last BLS key byte. |
| `parameter` | Flip the low bit of the first leanXMSS key byte. |
| `root` | Flip the low bit of the last leanXMSS key byte. |

`chain_high_bit` and `chain_max` exercise the encoder beyond the 64-bit chain IDs of EthLib's EVM.

The test `bindings/python/tests/blocks/test_pq_registration_predeploys.py` reads these files and never rewrites them.
`SHA256SUMS` pins them.
