module

public import EthLib.Networking.Encoding.Uvarint

/-!
# `Networking.Encoding.Multihash`

The layout of a [multihash][multihash]: the code of the hash function, the digest size, the digest.

The code and the size are unsigned varints, and the size counts the bytes of the digest.

No table of hash functions is read, so any code is accepted.

[multihash]: https://github.com/multiformats/multihash/blob/b43ec1026a610fa87878e53b3daecf3a14b3ef6f/README.md#format
-/

@[expose] public section

namespace EthLib.Networking.Encoding.Multihash

/-- Why bytes are not a multihash. -/
inductive MultihashError where
  /-- The code or the digest size is not an unsigned varint. -/
  | varint (error : Uvarint.UvarintError)
  /-- The digest size says `size` bytes, but `actual` bytes follow it. -/
  | length (size actual : Nat)
  deriving Repr, DecidableEq

/-- The code of the hash function and the digest of a multihash. -/
def read (bytes : List UInt8) : Except MultihashError (Nat × List UInt8) := do
  -- The code of the hash function.
  let (code, rest) ← (Uvarint.decode bytes).mapError .varint
  -- The digest size, then the digest.
  let (size, digest) ← (Uvarint.decode rest).mapError .varint
  -- The digest is the rest of the bytes, of exactly that size.
  if size ≠ digest.length then throw (.length size digest.length)
  return (code, digest)

end EthLib.Networking.Encoding.Multihash
