# Wycheproof HMAC, HKDF and PBKDF2 test sets

The HMAC-SHA-256, HKDF-SHA-256, HMAC-SHA-512 and PBKDF2-HMAC-SHA-512 vectors of Wycheproof, copied byte for byte.

- Files: `testvectors_v1/hmac_sha256_test.json`, `testvectors_v1/hkdf_sha256_test.json`,
  `testvectors_v1/hmac_sha512_test.json`, `testvectors_v1/pbkdf2_hmacsha512_test.json`
- Repository: [`C2SP/wycheproof`](https://github.com/C2SP/wycheproof)
- Commit: `c0cfeee0654850a5f407628a00381e6e685227cd`
- Licence: Apache 2.0 (`LICENSE`)

`SHA256SUMS` pins the five files.

The HMAC set holds 174 cases with keys of 16, 32 and 65 bytes, and tags of 16 or 32 bytes.
A 16-byte tag is the first half of the full tag.
Its invalid cases have a modified tag, which must differ from the tag that EthLib computes.

The HKDF set holds 86 cases, with empty salts and outputs up to the maximum of 8160 bytes.
Some cases have distinct inputs with the same output, because HMAC pads a short salt with zeros and hashes a long one.
Its invalid cases ask for 8161 bytes, which HKDF must reject.

The HMAC-SHA-512 set holds 174 cases with keys of 32, 64 and 65 bytes, and tags of 32 or 64 bytes.
A 32-byte tag is the first half of the full tag.

The PBKDF2-HMAC-SHA-512 set holds 58 valid cases, each with 4096 iterations and outputs of up to 65 bytes.
