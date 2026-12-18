# PQ deposit key conversions

We chose these byte strings to check the boundary in the [PQ reference](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/specs/_features/pq/beacon-chain.md#new-compute_deposit_pubkey).
Both cases end with the same 40-byte payload.
In `byte7` the last prefix byte is `a5`, so the key is legacy and the deposit key is the derived XMSS key.
In `byte8` the whole 8-byte prefix is zero, so the deposit key is the payload itself, whose first byte is `80`.
Neither case needs a valid BLS encoding.

Each derived value is the first 40 bytes of SHAKE256 of the 48-byte key followed by one domain byte.
Use `00` for the XMSS key and `01` for the VRF root.
OpenSSL 4.0.3 supplies the expected digests.
The commands below use `xxd` (2025-08-24) to decode each 49-byte input and print the digests in fixture order.

```sh
printf 00000000000000a58041221008fe0102aabbccddeeff9000112233445566778899aabbccddeeff030405060708090a0b00 | xxd -r -p | openssl dgst -shake256 -xoflen 40
printf 00000000000000a58041221008fe0102aabbccddeeff9000112233445566778899aabbccddeeff030405060708090a0b01 | xxd -r -p | openssl dgst -shake256 -xoflen 40
printf 00000000000000008041221008fe0102aabbccddeeff9000112233445566778899aabbccddeeff030405060708090a0b00 | xxd -r -p | openssl dgst -shake256 -xoflen 40
printf 00000000000000008041221008fe0102aabbccddeeff9000112233445566778899aabbccddeeff030405060708090a0b01 | xxd -r -p | openssl dgst -shake256 -xoflen 40
```
