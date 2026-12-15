module

public import EthLib.Cryptography.Proofs.Models.Octets
public import EthLib.Base.ByteOrder
import EthLib.Base.Proofs.ByteOrder

/-!
# Proofs: the octets of the code are the octets of the models

The little-endian encoding and reading of the code are those of the models, for every length.
-/

@[expose] public section

namespace EthLib.Cryptography.Models

/-- The code's little-endian encoding is the models'. -/
theorem toList_toLE_eq_leBytes (n x : Nat) :
    (Base.ByteOrder.toLE n x).toList = leBytes n x := by
  apply List.ext_getElem?
  intro k
  rw [getElem?_leBytes, Vector.getElem?_toList, Base.ByteOrder.toLE_eq_div]
  split
  · simp [*]
  · simp [*]

/-- The code's little-endian reading is the models'. -/
theorem ofLE_eq_leNum {n : Nat} (v : Vector UInt8 n) :
    Base.ByteOrder.ofLE v = leNum v.toList := by
  rw [Base.ByteOrder.ofLE_eq_foldr, leNum_eq_foldr]

end EthLib.Cryptography.Models
