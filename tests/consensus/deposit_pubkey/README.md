# PQ deposit key conversions

These are locally authored byte strings, not upstream vectors. Both use the same asymmetric 32-byte payload. In `byte15` the final prefix byte is `a5`: the deposit key is the legacy XMSS digest. In `byte16` the entire prefix is zero: the first nonzero byte is the payload's `80`, and the deposit key is the payload itself. Neither case needs a valid BLS encoding.

The independent hash program was Foundry `cast` 1.10.0. These commands hash the four literal 49-byte preimages, in fixture order (XMSS then VRF for each key). No EthLib function or consensus reference program supplies an expected value.

```sh
cast keccak 0x000000000000000000000000000000a58041221008fe0102aabbccddeeff9000112233445566778899aabbccddeeff0300
cast keccak 0x000000000000000000000000000000a58041221008fe0102aabbccddeeff9000112233445566778899aabbccddeeff0301
cast keccak 0x000000000000000000000000000000008041221008fe0102aabbccddeeff9000112233445566778899aabbccddeeff0300
cast keccak 0x000000000000000000000000000000008041221008fe0102aabbccddeeff9000112233445566778899aabbccddeeff0301
```
