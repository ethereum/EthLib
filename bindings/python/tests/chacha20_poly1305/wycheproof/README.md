# Wycheproof ChaCha20-Poly1305 test set

The ChaCha20-Poly1305 vectors of Wycheproof, copied byte for byte.

- File: `testvectors_v1/chacha20_poly1305_test.json`
- Repository: [`C2SP/wycheproof`](https://github.com/C2SP/wycheproof)
- Commit: `c0cfeee0654850a5f407628a00381e6e685227cd`
- Licence: Apache 2.0 (`LICENSE`)

`SHA256SUMS` pins both files.

The set holds 325 cases, each a key, a nonce, the additional data, a message, its ciphertext and its tag.
The 256 valid cases include edge cases of the ciphertext, of Poly1305 and of its one-time key.
Of the 69 invalid cases, 60 have a modified tag, which decryption must reject.
The other 9 have a nonce that is not the 12 bytes RFC 8439 §2.8 requires, and an empty message and tag.
Both directions reject them.
