# Vendored NIST test vectors

The byte-oriented SHAKE256 files of the NIST CAVP SHA-3 test vectors, CAVS 19.0, copied as is.
CAVP is NIST's Cryptographic Algorithm Validation Program.

- Files:
  - `SHAKE256ShortMsg.rsp`
  - `SHAKE256LongMsg.rsp`
  - `SHAKE256VariableOut.rsp`
  - `SHAKE256Monte.rsp`
- Archive: [`shakebytetestvectors.zip`](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/sha3/shakebytetestvectors.zip)
- Archive sha256: `debfebc3157b3ceea002b84ca38476420389a3bf7e97dc5f53ea4689a16de4c7`
- Licence: public domain (NIST material)

`SHA256SUMS` pins the files.
To check the pin, run this from the directory:

```text
sha256sum -c SHA256SUMS
```

The short-message and long-message files give 256 bits of output for each message.
The variable-output file gives outputs of 16 to 2000 bits for messages of 256 bits.
The Monte Carlo file gives a seed and 100 checkpoints of a chain of outputs.
Section 6.3.3 of the SHA-3 Validation System (SHA3VS) describes that chain.

The pin only shows that the files have not changed since they were copied.
To check the copy against NIST, download the archive above and compare the files.
