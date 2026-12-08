# Vendored hash vectors of EIP-8141 and EIP-8250

Each file lists frame transactions with the signature hash, the proof digests, the witness hash and the transaction hash that the EIP computes for them.

The EIP-8141 transactions have no nonce key, so Hegotá accepts their form.

Most EIP-8250 transactions have nonce keys, which only the provisional fork accepts.

- Repository: [`ethereum/EIPs`](https://github.com/ethereum/EIPs).
- Commit: `d44d2fd4d748a6b5620529e377349d865e9fc7f0`.
- Files: `assets/eip-8141/transaction-hash-vectors.json`, saved as `eip8141_transaction_hash_vectors.json`, and `assets/eip-8250/transaction-hash-vectors.json`, saved as `eip8250_transaction_hash_vectors.json`.
- Licence: CC0-1.0, as the EIPs state for their assets.

The files are copied byte for byte, and `SHA256SUMS` pins them.
To check the pin, run this from the directory:

```text
sha256sum -c SHA256SUMS
```
