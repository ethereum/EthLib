# Vendored hash vectors of EIP-8141

Each complete transaction has a signing preimage, both signature hashes, a transaction hash and a payload hash.
Three cases also list their resolved claims.

Two inputs set `ELIDED_FLAG`, so the transaction decoder rejects them.
The signer can hash the partially elided `mixed-stripped` input, which shares its identifier with `mixed`.

- Repository: [`ethereum/EIPs`](https://github.com/ethereum/EIPs).
- Commit: `fe87cdec84fe63ad65fe6976fb9268d81a1beb0c`.
- File: `assets/eip-8141/transaction-hash-vectors.json`, saved as `eip8141_transaction_hash_vectors.json`.
- Licence: CC0-1.0, as the EIPs state for their assets.

The file is copied byte for byte, and `SHA256SUMS` pins it.
To check the pin, run this from the directory:

```text
sha256sum -c SHA256SUMS
```
