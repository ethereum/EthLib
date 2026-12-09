"""Write the case of a leanSPHINCS signature of a message, by leanVM's Python bindings."""

import sys

import py_lean_pq

# The secret key of the case: its 32-byte SK.seed.
SEED = bytes(range(32))


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit("usage: generate.py <32-byte message in hex>")
    message = bytes.fromhex(sys.argv[1].removeprefix("0x"))
    if len(message) != 32:
        raise SystemExit("the message is not 32 bytes")
    key = py_lean_pq.SphincsSecretKey.from_seed(SEED)
    signature = key.sign(message)
    # It raises on an invalid signature, so no case is written for one.
    py_lean_pq.sphincs_verify(key.public_key, message, signature)
    print("input:")
    print(f"  seed: '0x{SEED.hex()}'")
    print(f"  message: '0x{message.hex()}'")
    print("output:")
    print(f"  public_key: '0x{key.public_key.hex()}'")
    print(f"  signature: '0x{signature.hex()}'")


if __name__ == "__main__":
    main()
