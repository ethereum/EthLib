# Vendored EIP-8253 account list

`targeted-accounts.json` lists the 28 mainnet accounts that EIP-8253 targets: nonce 0, no code and
some storage.
It is the asset of the EIP, and the test of the chain configuration compares the mainnet list with it.

- Repository: [`ethereum/EIPs`](https://github.com/ethereum/EIPs).
- Commit: `edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d`.
- File: `assets/eip-8253/targeted-accounts.json`.
- Licence: CC0-1.0, as the EIP states for its assets.

The file is copied byte for byte, and `SHA256SUMS` pins it.
To check the pin, run this from the directory:

```text
sha256sum -c SHA256SUMS
```
