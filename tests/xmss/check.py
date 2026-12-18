"""Check the EIP-8483 proof of possession with Lean and leanVM's Python binding."""

import subprocess
from importlib.metadata import version
from pathlib import Path

import py_lean_pq as pq

HERE = Path(__file__).resolve().parent
REQUEST = HERE.parent / "execution/pq_registration/proof_of_possession.json"


def rejected(key: bytes, message: bytes, signature: bytes) -> None:
    """Require a signature rejection at the expected leaf."""
    leaf = int.from_bytes(signature[:4], "big")
    try:
        pq.xmss_verify(key, message, signature)
    except pq.LeanPqError as error:
        assert str(error) == f"leanXMSS signature at leaf index {leaf} does not verify"
    else:
        raise AssertionError(f"accepted the altered proof at leaf {leaf}")


def main() -> None:
    """Check the bytes sent to both verifiers and repeat the three mutations in Python."""
    assert version("py-lean-pq") == "0.25.0"
    assert pq.PROTOCOL_VERSION == 12
    result = subprocess.run(
        [HERE / ".lake/build/bin/check-xmss", REQUEST],
        check=True,
        stdout=subprocess.PIPE,
        text=True,
        timeout=30,
    )
    key, message, signature = (
        bytes.fromhex(x.removeprefix("0x")) for x in result.stdout.splitlines()
    )
    assert (len(key), len(message), len(signature)) == (40, 40, 2264)
    assert signature[:4] == bytes.fromhex("04030201")
    # Computed independently with PyCryptodome 3.23.0 from the sys-asm request on chain 31337.
    assert (
        message.hex()
        == "982f620214d7b67784a378576e629618c865c86c3b4ac7773c06ee5b22d90eaa0000000000000000"
    )
    assert pq.xmss_verify(key, message, signature) is None
    rejected(key[20:] + key[:20], message, signature)
    rejected(key, message, signature[:4][::-1] + signature[4:])
    rejected(key, message[:-1] + b"\x01", signature)
    print("Both verifiers accepted the sys-asm proof and rejected all three mutations.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    main()
