module

public import EthLib.Cryptography.Hash.Sha512

/-!
# Exports: SHA-512

The C export of SHA-512, FIPS 180-4 §6.4, for the Python bindings.

SHA-512 is total, so the export has no error path.
-/

public section

namespace EthLib.Cryptography.Hash.Exports

/-- The 64-byte SHA-512 digest of a message, FIPS 180-4 §6.4. -/
@[export eth_sha512]
def sha512 (data : ByteArray) : ByteArray :=
  Sha512.hash data

end EthLib.Cryptography.Hash.Exports
