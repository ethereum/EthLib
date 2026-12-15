"""Write the case of a leanSPHINCS signature of a message, by lean-sphincs's Python reference."""

import sys

# `sphincs.py` of lean-sphincs, from the `evm` directory that the first argument names.
if len(sys.argv) != 3:
    raise SystemExit("usage: generate.py <evm directory of lean-sphincs> <36-byte message in hex>")
sys.path.insert(0, sys.argv[1])
import sphincs  # noqa: E402

# The secret key of the case: its 32-byte seed, for the standard profile.
SEED = bytes(range(32))


def main() -> None:
    message = bytes.fromhex(sys.argv[2].removeprefix("0x"))
    if len(message) != sphincs.MSG_LEN:
        raise SystemExit(f"the message is not {sphincs.MSG_LEN} bytes")
    public_key, secret_key = sphincs.keygen(SEED, sphincs.STANDARD)
    signature = sphincs.sign(secret_key, message)
    # No case is written for a signature that the reference rejects.
    if not sphincs.verify(public_key, message, signature):
        raise SystemExit("the reference rejects its own signature")
    print("input:")
    print(f"  seed: '0x{SEED.hex()}'")
    print(f"  message: '0x{message.hex()}'")
    print("output:")
    print(f"  public_key: '0x{public_key.hex()}'")
    print(f"  signature: '0x{signature.hex()}'")


if __name__ == "__main__":
    main()
