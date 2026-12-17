"""The leanVM aggregate check used by the PQ consensus exports."""


def verify(proof: bytes, claims: list[tuple[bytes, bytes]]) -> bool:
    """Verify the key and message pairs supplied by Lean under protocol 6."""
    try:
        import py_lean_pq
    except ModuleNotFoundError as error:
        if error.name != "py_lean_pq":
            raise
        raise ModuleNotFoundError(
            "PQ aggregate verification requires Python 3.11 or later and the ethlib[pq] extra"
        ) from error

    # Protocol 6 is that of the statement package pinned in lake-manifest.json, and of 0.23.0.
    if py_lean_pq.PROTOCOL_VERSION != 6:
        raise RuntimeError("PQ aggregate verification requires leanVM protocol 6")
    try:
        py_lean_pq.Aggregate.from_bytes(proof, claims)
    except py_lean_pq.LeanPqError as error:
        # The backend uses this exception for both proof failures and setup errors.
        # The messages of a malformed and a rejected proof in 0.23.0: recheck them on a bump.
        if str(error) in (
            "malformed aggregate: the bytes are not a leanVM aggregate proof",
            "the aggregate does not prove the given claims",
        ):
            return False
        raise
    return True
