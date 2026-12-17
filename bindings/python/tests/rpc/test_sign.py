"""The personal digest of ERC-191 against the example of eth_sign in ethereum/execution-apis."""

from pathlib import Path

from hypothesis import given, strategies as st

from ethlib.cryptography import keccak, secp256k1
from ethlib.execution import transactions
from json_values import as_list, as_str
from yaml_values import load

# `fixtures/README.md` gives the origin of the file and its licence.
SIGN = Path(__file__).resolve().parent / "fixtures" / "eth" / "sign.yaml"


def _hex(text: str) -> bytes:
    return bytes.fromhex(text.removeprefix("0x"))


def _example() -> tuple[bytes, bytes, bytes]:
    """The address, the message and the signature of the example of `eth_sign`."""
    (method,) = [m for m in as_list(load(SIGN)) if as_str(m, "name") == "eth_sign"]
    (example,) = as_list(method, "examples")
    address = as_str(example, "params", 0, "value")
    message = as_str(example, "params", 1, "value")
    signature = as_str(example, "result", "value")
    return _hex(address), _hex(message), _hex(signature)


def test_eth_sign_example_recovers_its_address() -> None:
    address, message, signature = _example()
    # The signature is `r || s || v`, with `v = 27 + y` for the parity `y` of `R`.
    public_key = secp256k1.recover(
        transactions.personal_digest(message), signature[:64], signature[64] - 27
    )
    # The address is the last 20 bytes of the Keccak-256 hash of the key without its `0x04`.
    assert keccak.keccak256(public_key[1:])[12:] == address


@given(st.binary(max_size=300))
def test_personal_digest_matches_decimal_length(message: bytes) -> None:
    # ERC-191, version 0x45: `0x19`, `Ethereum Signed Message:\n`, the length, the message.
    # The length is in decimal, as EthLib writes it; ERC-191 does not name the base.
    signed = b"\x19Ethereum Signed Message:\n" + str(len(message)).encode() + message
    assert transactions.personal_digest(message) == keccak.keccak256(signed)
