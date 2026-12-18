"""Write the signed proof of possession of the EIP-8483 contract tests of sys-asm."""

import json
import re
import sys
from pathlib import Path

source, out = Path(sys.argv[1]), Path(sys.argv[2])
text = source.read_text()
# The request of `smokeRequest`: BLS key, leanXMSS key, extra PQ data, sweep threshold and proof.
body = text[text.index("function smokeRequest()") :]
body = body[: body.index("\n  }\n")]


def literal(name: str) -> str:
    """The first hex literal that the variable `name` takes in the request."""
    found = re.search(rf"bytes memory {name} = [^;]*?hex\"([0-9a-f]*)\"", body, re.S)
    assert found is not None, name
    value = found.group(1)
    assert isinstance(value, str), name
    return value


signature = "".join(re.findall(r'hex"([0-9a-f]*)"', body[body.index("bytes memory sig") :]))
# The test signs at leaf 0x04030201 and runs it on chain 31337, as its comment says.
assert "for chainId 31337" in text
case = {
    "chain_id": 31337,
    "bls_pubkey": literal("bls"),
    "xmss_pubkey": literal("xmss"),
    "extra_pq_data": literal("extra"),
    "sweep_threshold": literal("sweep"),
    "signature": signature,
}
assert len(case["signature"]) == 2 * 2264, len(case["signature"])
out.write_text(json.dumps(case, indent=2) + "\n")
