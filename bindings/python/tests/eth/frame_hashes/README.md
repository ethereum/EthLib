# Vendored hash vectors of EIP-8141

Each complete transaction has a signing preimage, both signature hashes, a transaction hash and a payload hash.
Three cases also list their resolved claims.

Two inputs set `ELIDED_FLAG`, so the transaction decoder rejects them.
The partially elided `mixed-stripped` input hashes to the identifier of `mixed`.
Only the Python helper of the tests hashes it, since an EthLib frame cannot carry that flag.

- Repository: [`ethereum/EIPs`](https://github.com/ethereum/EIPs).
- Commit: `9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1`.
- File: `assets/eip-8141/transaction-hash-vectors.json`, saved as `eip8141_transaction_hash_vectors.json`.
- Licence: CC0-1.0, as the EIPs state for their assets.

The file is copied byte for byte, and `SHA256SUMS` pins it.
To check the pin, run this from the directory:

```text
sha256sum -c SHA256SUMS
```
