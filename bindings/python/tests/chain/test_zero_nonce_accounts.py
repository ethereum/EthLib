"""The accounts of EIP-8253 that each chain lists, against the asset of the EIP."""

import json
from pathlib import Path

import pytest

from ethlib.chain import chain_config

# The mainnet accounts with nonce 0, no code and some storage, in the order of the file.
_ASSET = Path(__file__).resolve().parent / "eip8253" / "targeted-accounts.json"
MAINNET = [entry["address"] for entry in json.loads(_ASSET.read_text())]


def test_mainnet_lists_the_accounts_of_the_eip() -> None:
    assert len(MAINNET) == 28
    assert chain_config("mainnet")["zeroNonceStorageAccounts"] == MAINNET


# The EIP gives an empty list to every chain where EIP-161 holds from genesis.
@pytest.mark.parametrize("name", ["hoodi", "sepolia"])
def test_test_networks_list_no_account(name: str) -> None:
    assert chain_config(name)["zeroNonceStorageAccounts"] == []
