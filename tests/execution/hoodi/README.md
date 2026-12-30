# The Hoodi genesis file

This file gives the genesis header fields and the allocation of the Hoodi test network.

It comes from the network's own repository:

- Repository: [`eth-clients/hoodi`](https://github.com/eth-clients/hoodi)
- Commit: `766d69ecc412b969d036535df8ef88e30e175113`
- File: `metadata/genesis.json`, copied without change
- Licence: MIT

Hoodi starts at Dencun, so its genesis header has the fields of Shapella and Dencun.

`bindings/python/tests/chain/test_hoodi.py` reads it and checks the published hash of the genesis block.

`SHA256SUMS` pins it.
