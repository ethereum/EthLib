"""Write the leanSPHINCS verification cases, with the verdicts of lean-sphincs's reference."""

import sys
from pathlib import Path

# `sphincs.py` of lean-sphincs, from the `evm` directory that the first argument names.
if len(sys.argv) != 2:
    raise SystemExit("usage: generate.py <evm directory of lean-sphincs>")
sys.path.insert(0, sys.argv[1])
import sphincs  # noqa: E402

# The known answer of `formal/Tests/Spec.lean`: the standard profile, the seed 80 81 … 9f.
SEED = bytes(range(0x80, 0xA0))
MESSAGE = bytes(range(0xA0, 0xC8))
PUBLIC_KEY = bytes.fromhex(
    "4b63438300850703518aa350eae47e8f786ec3f6759fa3bee2fadfab29a18c6a067d5ec9a48c4e48"
)

# Where each part of a signature starts: the randomizer, the FORS openings, then three layers.
N, K, A, V = sphincs.N, sphincs.K, sphincs.A, sphincs.V
FORS = N
BOTTOM = N + K * (A + 1) * N
MIDDLE = BOTTOM + 4 + V * N + 5 * N
TOP = MIDDLE + 4 + V * N + 5 * N


def flip(data: bytes, index: int) -> bytes:
    """The bytes with the low bit of one byte flipped."""
    return data[:index] + bytes([data[index] ^ 1]) + data[index + 1 :]


def write(name: str, public_key: bytes, message: bytes, signature: bytes) -> None:
    """Write one case, with the reference's verdict, or null for an input of a wrong length."""
    lengths = (len(public_key), len(message), len(signature))
    if lengths == (2 * N, sphincs.MSG_LEN, sphincs.SIG):
        output = "true" if sphincs.verify(public_key, message, signature) else "false"
    else:
        output = "null"
    directory = Path(__file__).parent / f"verify_{name}"
    directory.mkdir(exist_ok=True)
    (directory / "data.yaml").write_text(
        "input:\n"
        f"  public_key: '0x{public_key.hex()}'\n"
        f"  message: '0x{message.hex()}'\n"
        f"  signature: '0x{signature.hex()}'\n"
        f"output: {output}\n"
    )


def main() -> None:
    public_key, secret_key = sphincs.keygen(SEED, sphincs.STANDARD)
    assert public_key == PUBLIC_KEY, public_key.hex()
    signature = sphincs.sign(secret_key, MESSAGE)
    write("valid_known_answer", public_key, MESSAGE, signature)
    tampered = {
        "randomizer": 0,
        "fors_secret": FORS,
        "fors_path_node": FORS + N,
        "bottom_counter": BOTTOM,
        "bottom_chain_value": BOTTOM + 4,
        "bottom_sibling": BOTTOM + 4 + V * N,
        "middle_counter": MIDDLE,
        "middle_chain_value": MIDDLE + 4,
        "middle_sibling": MIDDLE + 4 + V * N,
        "top_counter": TOP,
        "top_chain_value": TOP + 4,
        "top_sibling": TOP + 4 + V * N,
        "top_last_sibling": sphincs.SIG - 1,
    }
    for name, index in tampered.items():
        write(f"tampered_{name}", public_key, MESSAGE, flip(signature, index))
    write("wrong_message", public_key, flip(MESSAGE, 0), signature)
    write("wrong_last_message_byte", public_key, flip(MESSAGE, sphincs.MSG_LEN - 1), signature)
    write("wrong_pk_seed", flip(public_key, 0), MESSAGE, signature)
    write("wrong_root", flip(public_key, N), MESSAGE, signature)
    write("short_public_key", public_key[:-1], MESSAGE, signature)
    write("short_message", public_key, MESSAGE[:32], signature)
    write("short_signature", public_key, MESSAGE, signature[:-1])
    write("long_signature", public_key, MESSAGE, signature + b"\x00")


if __name__ == "__main__":
    main()
