# SSZ test vectors of ssz-specs

The files here are the test vectors of the SSZ specification repository.

- Repository: [`ethereum/ssz-specs`](https://github.com/ethereum/ssz-specs)
- Release: `v0.2.0`
- Commit: `ce349963b90f029d510a28279b5042ed199c3bc6`
- Archive: `ssz-test-vectors-v0.2.0.tar.gz`
- Archive sha256: `a4431f19f99b6f153517cc53c96a0aba6e0713255e7283f795452b13ca91a776`
- Files: every file of the archive, under `fixtures/`, copied without change to the same path
- Cases: 575, in six formats; `fixtures/README.md` describes each
- Authors: the Ethereum Foundation
- Licence: MIT, under the notice below

A case of the format `ssz` names a type, and gives a value, its SSZ bytes and its hash tree root, or bytes that no value of the type has and the reason for the rejection.
The other formats give a type that the specification calls illegal, a path and its generalized index, a Merkle proof, a multiproof, or a JSON document of a value.

Each case carries the declaration of its type.
The test `bindings/python/tests/ssz/test_ssz_specs.py` writes the declaration out in the tagged form of the bindings, and reads each value through the JSON mapping of the bindings.
Nine cases never reach EthLib.
Eight illegal declarations break a rule that the tagged form cannot express, such as a surplus key, a negative count, a layout position other than 0 or 1, or a width of no whole number of bytes, so the reader of the test refuses them under the reason of the case.
One path holds the position -1, which the bindings refuse as a negative int.
Some cases carry `stricterThanSpec`: the release refuses an input that the specification admits, such as a Merkle proof of index 1 or a repeated index of a multiproof.
EthLib refuses each of them too, by its own choice, so the test holds them to the refusal.
The JSON reader of EthLib also refuses some documents that the Python reference reads, such as a byte written as a JSON number, and no case asks for them.
It reads these files and never rewrites them.
`SHA256SUMS` pins each file, and the test also checks the digest that `fixtures/index.json` gives each case.

```text
MIT License

Copyright (c) 2025 Ethereum Foundation

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
