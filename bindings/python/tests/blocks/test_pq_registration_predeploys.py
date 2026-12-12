"""The PQ registration contracts of EIP-8483, against the values of hegota-devnet-0."""

from typing import Final

from ethlib.cryptography.keccak import keccak256
from ethlib.execution import blocks
from ethlib.serialization import rlp
from ethlib.state import state_root
from rlp_items import as_bytes, as_list

# The address, code size and code hash of each contract, from the hegota-devnet-0 note:
# https://notes.ethereum.org/@ethpandaops/hegota-devnet-0
# The note says that the code is byte-identical to the runtime code of EIP-8483.
VALIDATOR: Final = (
    bytes.fromhex("0000a087e18201adfab5f03b33cb571f7e158344"),
    1297,
    bytes.fromhex("9c834d0c1bdf2e65eb4070ab448457de21f80f3bdffc227a2ffce1b13b012c22"),
)
BUILDER: Final = (
    bytes.fromhex("00001d225e8c1148b8f9c412a514727f9808ee20"),
    1275,
    bytes.fromhex("cd3c2a3262cd9c9353a5f0728a5102efdc93db933745d3a66c9e74654703d09d"),
)

# The constructor of EIP-8483 stores EXCESS_PRE_FORK, 2**256 - 2, in slot 0.
EXCESS_SLOT: Final = bytes(32)
EXCESS_PRE_FORK: Final = 2**256 - 2


def _accounts() -> dict[bytes, list[bytes | list]]:
    """The accounts that the export gives, by address."""
    entries = [as_list(entry) for entry in as_list(rlp.decode(blocks.pq_registration_predeploys()))]
    return {as_bytes(entry[0]): entry for entry in entries}


def test_the_export_holds_exactly_the_two_contracts() -> None:
    assert sorted(_accounts()) == sorted([VALIDATOR[0], BUILDER[0]])


def test_each_contract_has_the_devnet_code_and_genesis_state() -> None:
    accounts = _accounts()
    for address, size, code_hash in (VALIDATOR, BUILDER):
        _, nonce, balance, code, storage = accounts[address]
        # The code is the runtime code that the devnet installs.
        assert len(as_bytes(code)) == size
        assert keccak256(as_bytes(code)) == code_hash
        # Each account has nonce 1 and no ether.
        assert rlp.decode_as("nat", rlp.encode(nonce)) == 1
        assert rlp.decode_as("u256", rlp.encode(balance)) == 0
        # The storage holds only the excess slot, at EXCESS_PRE_FORK.
        slots = [[as_bytes(item) for item in as_list(slot)] for slot in as_list(storage)]
        assert len(slots) == 1
        key, word = slots[0]
        assert key == EXCESS_SLOT
        assert rlp.decode_as("u256", rlp.encode(word)) == EXCESS_PRE_FORK


# The root of the empty trie, which a state without accounts has.
EMPTY_ROOT: Final = bytes.fromhex(
    "56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421"
)


def test_the_accounts_read_back_as_a_state() -> None:
    root = state_root(blocks.pq_registration_predeploys())
    assert len(root) == 32
    assert root != EMPTY_ROOT
