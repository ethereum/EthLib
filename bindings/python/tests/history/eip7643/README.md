# The accumulator of EIP-7643

`eip-7643.md.txt` is EIP-7643, the accumulator of the mainnet blocks before the Merge.
It gives the root of the frozen accumulator, and lists the root of each of its 1897 epochs as test cases.
It is the file `EIPS/eip-7643.md` below, renamed so that the Markdown checks of the repository skip it.

- Repository: [`ethereum/EIPs`](https://github.com/ethereum/EIPs).
- Commit: `edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d`.
- File: `EIPS/eip-7643.md`.
- Licence: CC0-1.0, as the file states.

The test `bindings/python/tests/history/test_header_proofs.py` reads the epoch roots.
It checks that they form the root that the EIP gives, and checks header proofs and an era1 file against them.
The file is copied byte for byte, and `SHA256SUMS` pins it.
