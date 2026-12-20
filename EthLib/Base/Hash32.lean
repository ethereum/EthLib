module

public import EthLib.Base.Bytes

/-!
# `Base.Hash32`

A 32-byte hash.
-/

@[expose] public section

namespace EthLib.Base

/-- A 32-byte hash. -/
abbrev Hash32 := Bytes32

/-- The 32 zero bytes.

No specification defines it as a constant. -/
def ZERO_HASH : Hash32 := Vector.replicate 32 0

end EthLib.Base
