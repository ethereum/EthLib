module

public import EthLib.Base.Bytes
public import EthLib.Cryptography.Hash.Blake2b.Digest

/-!
# Exports: BLAKE2b

The unkeyed sequential BLAKE2b digests with exactly 16 personalization bytes.
-/

public section

namespace EthLib.Cryptography.Hash.Blake2b.Exports

/-- Unkeyed sequential BLAKE2b-256 with 16-byte personalization.

Rejects a personalization that is not 16 bytes. -/
@[export eth_blake2b_256]
def hash256 (data personal : ByteArray) : Option ByteArray := do
  let p ← EthLib.Base.exactBytes? 16 personal
  return ⟨(Blake2b.hash256 p data).toArray⟩

/-- Unkeyed sequential BLAKE2b-512 with 16-byte personalization.

Rejects a personalization that is not 16 bytes. -/
@[export eth_blake2b_512]
def hash512 (data personal : ByteArray) : Option ByteArray := do
  let p ← EthLib.Base.exactBytes? 16 personal
  return ⟨(Blake2b.hash512 p data).toArray⟩

end EthLib.Cryptography.Hash.Blake2b.Exports
