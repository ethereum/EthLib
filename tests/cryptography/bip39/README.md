# BIP-39 English word list

`english.txt` is the English word list of BIP-39, copied byte for byte.

- File: `bip-0039/english.txt`
- Repository: [`bitcoin/bips`](https://github.com/bitcoin/bips)
- Commit: `0d1b892ddb21c22def4af4541bfed7a2a3480e4a`
- Licence: MIT, as BIP-39 states in its section "Copyright"

`SHA256SUMS` pins the file.

The file holds 2048 lowercase ASCII words, one per line, in increasing order.
The index of a word is its line number, counted from 0.

The Lean word list is generated from this file:

```bash
uv run --no-project --python 3.12 python scripts/generate_bip39_wordlist.py
```

With `--check`, the command checks the Lean word list without writing it.
The Python suite reads the file too, to build its own sentences as an oracle.
