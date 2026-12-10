# PQ deposit key conversions

These are locally authored byte strings, not upstream vectors.
Both cases end with the same 36-byte payload.
In `byte11` the last prefix byte is `a5`, so the key is legacy and the deposit key is the derived XMSS key.
In `byte12` the whole 12-byte prefix is zero, so the deposit key is the payload itself, whose first byte is `80`.
Neither case needs a valid BLS encoding.

Each derived value is the first 36 bytes of SHAKE256 of the 48-byte key followed by one domain byte: `00` for the XMSS key, `01` for the VRF root.
The independent hash program was the `openssl dgst` command of OpenSSL 3.5.5, with `xxd` of 2025-11-26 to turn the hexadecimal preimage into bytes.
The commands below hash the four literal 49-byte preimages in fixture order: XMSS, then VRF, for each key.
No EthLib function or consensus reference program supplies an expected value.

```sh
printf 0000000000000000000000a58041221008fe0102aabbccddeeff9000112233445566778899aabbccddeeff030405060700 | xxd -r -p | openssl dgst -shake256 -xoflen 36
printf 0000000000000000000000a58041221008fe0102aabbccddeeff9000112233445566778899aabbccddeeff030405060701 | xxd -r -p | openssl dgst -shake256 -xoflen 36
printf 0000000000000000000000008041221008fe0102aabbccddeeff9000112233445566778899aabbccddeeff030405060700 | xxd -r -p | openssl dgst -shake256 -xoflen 36
printf 0000000000000000000000008041221008fe0102aabbccddeeff9000112233445566778899aabbccddeeff030405060701 | xxd -r -p | openssl dgst -shake256 -xoflen 36
```
