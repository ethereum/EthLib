# Vendored hash vectors of EIP-8141

The file lists frame transactions with the signature hash, its 40-byte form, the proof digests, the witness hash and the transaction hash that the EIP computes for them.
Three cases also list their resolved claims.

The transactions have no nonce key, so Hegotá accepts their form.

- Repository: [`ethereum/EIPs`](https://github.com/ethereum/EIPs).
- Commit: `e20631d9bdb1971a07c4670519237f5477c8d6cf`.
- File: `assets/eip-8141/transaction-hash-vectors.json`, saved as `eip8141_transaction_hash_vectors.json`.
- Licence: CC0-1.0, as the EIPs state for their assets.

The file is copied byte for byte, and `SHA256SUMS` pins it.
To check the pin, run this from the directory:

```text
sha256sum -c SHA256SUMS
```
