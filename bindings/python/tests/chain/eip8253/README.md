# Vendored EIP-8253 account list

`targeted-accounts.json` lists the 28 mainnet accounts that EIP-8253 targets: nonce 0, no code and
some storage.
It is the asset of the EIP, and the test of the chain configuration compares the mainnet list with it.

- Repository: [`ethereum/EIPs`](https://github.com/ethereum/EIPs).
- Commit: `d44d2fd4d748a6b5620529e377349d865e9fc7f0`.
- File: `assets/eip-8253/targeted-accounts.json`.
- Licence: CC0-1.0, as the EIP states for its assets.

The file is copied byte for byte, and `SHA256SUMS` pins it.
To check the pin, run this from the directory:

```text
sha256sum -c SHA256SUMS
```
