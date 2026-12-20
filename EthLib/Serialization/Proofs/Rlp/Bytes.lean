module

import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.ByteList
public import EthLib.Serialization.Rlp.Decode

/-!
# `Serialization.Proofs.Rlp.Bytes`

The decoder reads a number from the bytes of an array between two positions.

The theorems below read that number as a fold over those bytes, seen as a list.
-/

@[expose] public section

namespace EthLib.Serialization.Rlp

open EthLib.Base (extract_toList_cons)

/-- Reading `k` bytes in base 256 is the fold of those bytes. -/
theorem readBigEndian_eq (input : ByteArray) (pos k acc : Nat) (hStop : pos + k ≤ input.size) :
    readBigEndian input pos k acc =
      (input.extract pos (pos + k)).data.toList.foldl
        (fun acc byte => 256 * acc + byte.toNat) acc := by
  induction k generalizing pos acc with
  | zero => simp [readBigEndian]
  | succ k ih =>
    rw [readBigEndian, ih (pos + 1) _ (by omega),
      extract_toList_cons input pos (pos + (k + 1)) (by omega) hStop, List.foldl_cons,
      show pos + 1 + k = pos + (k + 1) by omega]
    rw [← getElem!_pos]

/-- Reading `k` bytes in base 256 from zero is the number they write. -/
theorem readBigEndian_zero (input : ByteArray) (pos k : Nat) (hStop : pos + k ≤ input.size) :
    readBigEndian input pos k 0
      = Base.ByteOrder.ofBE (input.extract pos (pos + k)).data.toList := by
  -- Both are the same left fold of Horner's rule, from zero.
  rw [readBigEndian_eq input pos k 0 hStop, Base.ByteOrder.ofBE_eq_foldl]

end EthLib.Serialization.Rlp
