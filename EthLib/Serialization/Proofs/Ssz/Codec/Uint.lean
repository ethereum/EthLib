module

public import EthLib.Serialization.Proofs.Ssz.Packing
public import EthLib.Serialization.Ssz.Codec.Deserialize

/-!
# Proofs: integers as bytes

An integer is written and read one byte at a time, the low byte first.

Each step peels one byte off, and leaves the same task one byte narrower.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- No bytes read as the integer zero. -/
theorem readUint_zero (data : Bytes) (start : Nat) (room : start + 0 ≤ data.size) :
    readUint data start 0 room = 0 := rfl

/-- An integer is read as its low byte, plus 256 times the integer the next bytes hold. -/
theorem readUint_succ (data : Bytes) (start width : Nat) (room : start + (width + 1) ≤ data.size) :
    readUint data start (width + 1) room =
      data[start].toNat + 256 * readUint data (start + 1) width (by omega) := by
  simp [readUint, Base.readBytes, Base.ByteOrder.ofLE_ofFn_succ, Nat.add_assoc, Nat.add_comm 1]

end EthLib.Serialization.Ssz
