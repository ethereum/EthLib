# BIP-39 test vectors

The test vectors that BIP-39 links from its section "Test vectors", copied byte for byte.

- File: `vectors.json`
- Repository: [`trezor/python-mnemonic`](https://github.com/trezor/python-mnemonic)
- Commit: `b57a5ad77a981e743f4167ab2f7927a55c1e82a8`
- Licence: MIT (`LICENSE`)

`SHA256SUMS` pins the two files.

The file holds 24 vectors for each of 12 word lists, 288 in all.
Each vector gives the entropy, the mnemonic sentence, the 64-byte seed and a BIP-32 extended key.
Every seed uses the passphrase `TREZOR`, as BIP-39 states.

The Japanese sentences are not in NFKD form: they separate words with U+3000, which NFKD maps to a space.
So these vectors also check the normalization of the sentence.
