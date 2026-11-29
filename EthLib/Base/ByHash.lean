module

public import EthLib.Base.Hash32
public import Std.Data.TreeMap.AdditionalOperations
public import Std.Data.TreeMap.Basic

/-!
# `Base.ByHash`

Values by 32-byte hash, each hash at most once, as a node keeps the blocks it knows.

A lookup takes time logarithmic in the number of hashes.
-/

@[expose] public section

namespace EthLib.Base

/-- Values by hash, each hash at most once. -/
abbrev ByHash (α : Type) := Std.TreeMap Hash32 α

namespace ByHash

variable {α : Type}

/-- The value at a hash, if the map holds the hash. -/
def lookup (m : ByHash α) (hash : Hash32) : Option α :=
  m[hash]?

end ByHash

end EthLib.Base
