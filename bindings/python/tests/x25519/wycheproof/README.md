# Wycheproof X25519 test set

The X25519 vectors of Wycheproof, copied byte for byte.

- File: `testvectors_v1/x25519_test.json`
- Repository: [`C2SP/wycheproof`](https://github.com/C2SP/wycheproof)
- Commit: `c0cfeee0654850a5f407628a00381e6e685227cd`
- Licence: Apache 2.0 (`LICENSE`)

`SHA256SUMS` pins both files.

The set holds 518 cases, each a private scalar, a public u-coordinate and their shared value.
Of these, 264 are valid and 254 are acceptable.
Wycheproof calls a case acceptable when a library may reject it, for example a public value on the twist or of low order.
X25519 of RFC 7748 §5 is defined on all of these inputs, so the test checks the shared value of every case.
The 31 cases with a low-order public value give the all-zero shared value.
RFC 7748 §6.1 lets a protocol reject that value, but X25519 itself returns it.
