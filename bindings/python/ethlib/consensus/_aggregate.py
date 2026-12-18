"""The leanVM aggregate check used by the PQ consensus exports."""


def verify(proof: bytes, claims: list[tuple[bytes, bytes]]) -> bool:
    """Verify the key and message pairs supplied by Lean under protocol 12."""
    try:
        import py_lean_pq
    except ModuleNotFoundError as error:
        if error.name != "py_lean_pq":
            raise
        raise ModuleNotFoundError(
            "PQ aggregate verification requires Python 3.11 or later and the ethlib[pq] extra"
        ) from error

    # Protocol 12 uses the same 40-byte keys and big-endian leaves as the Lean verifier.
    if py_lean_pq.PROTOCOL_VERSION != 12:
        raise RuntimeError("PQ aggregate verification requires leanVM protocol 12")
    try:
        py_lean_pq.Aggregate.from_bytes(proof, claims)
    except py_lean_pq.LeanPqError as error:
        # The backend uses this exception for both proof failures and setup errors.
        # Recheck both failure messages when updating py-lean-pq from 0.25.0.
        if str(error) in (
            "malformed aggregate: the bytes are not a leanVM aggregate proof",
            "the aggregate does not prove the given claims",
        ):
            return False
        raise
    return True
