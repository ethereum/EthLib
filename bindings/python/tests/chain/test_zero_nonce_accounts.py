"""The accounts of EIP-8253 that each chain lists, against the published mainnet list."""

import pytest

from ethlib.chain import chain_config

# The 28 mainnet accounts with nonce 0, no code and some storage, in the order of the file.
#
# File: assets/eip-8253/targeted-accounts.json
# Repository: ethereum/EIPs
# Commit: 0cc66cb8a489925c5a56ff2df112cbcd1293c148
MAINNET = [
    "0xf468bcbc4a0bfdb06336e773382c5202e674db71",
    "0xd8253352f6044cfe55bcc0748c3fa37b7df81f98",
    "0x5983c6ac846dcf85fbbc4303f43eb91c379f79ae",
    "0xde425ad4b8d2d9e0e12f65cbcd6d55f447b44083",
    "0x50b1497068bae652df3562eb8ea7677ff84477fa",
    "0x8398ff6c618e9515468c1c4b198d53666cbe8462",
    "0x6f156dbf8ed30e53f7c9df73144e69f65cbb7e94",
    "0x2c081ed1949d7dd9447f9d96e509befe576d4461",
    "0xdb7c577b93baeb56dab50af4d6f86f99a06b96a2",
    "0x14725085d004f1b10ee07234a4ab28c5ad2a7b9e",
    "0xae3703584494ade958ad27ec2d289b7a67c19e90",
    "0x7d6ae067de8d44ae1a08750e7d626d61a623c44a",
    "0x4d149eb99bdeefc1f858f8fd22289c6beae99f2c",
    "0x361d7a60b43587c7f6bba4f9fd9642747f65210a",
    "0xb619f45637c39ca49a41ac64c11637a0a194455e",
    "0x5071cb62aa170b7f66b26cae8004d90e6078bb1e",
    "0xadd92e0650457c5db0c4c08cbf7ca580175d33d2",
    "0x3311c08066580cb906a7287b6786e504c2ebd09f",
    "0x02820e4bee488c40f7455fdca53125565148708f",
    "0xe62dc49c92fa799033644d2a9afd7e3babe5a80a",
    "0x5cc182fabfb81a056b6080d4200bc5150673d06f",
    "0xf4a835ec1364809003de3925685f24cd360bdffe",
    "0xfc4465f84b29a1f8794dc753f41bef1f4b025ed2",
    "0x40490c9c468622d5c89646d6f3097f8eaf80c411",
    "0xa21b22389bfc1cd6bc7ba19a4fc96adc3d0fe074",
    "0x59ec0410867828e3b8c23dd8a29d9796ef523b17",
    "0x19272418753b90d9a3e3efc8430b1612c55fcb3a",
    "0xfee7707fa4b8c0a923a0e40399db3e7ce26069c6",
]


def test_mainnet_lists_the_accounts_of_the_eip() -> None:
    assert chain_config("mainnet")["zeroNonceStorageAccounts"] == MAINNET


# The EIP gives an empty list to every chain where EIP-161 holds from genesis.
@pytest.mark.parametrize("name", ["hoodi", "sepolia"])
def test_test_networks_list_no_account(name: str) -> None:
    assert chain_config(name)["zeroNonceStorageAccounts"] == []
