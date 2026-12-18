module

public import Mathlib.Data.Nat.Log
public import EthLib.Serialization.Proofs.Ssz.Codec.CanonicalBits
public import EthLib.Serialization.Proofs.Ssz.Merkle.Merkleize

/-!
# Proofs: the tree depth and the highest set bit are base-2 logarithms

The depth of the padded tree over `n` leaves is `ceil(log_2(n))`.

The delimiter of a bitlist sits at position `floor(log_2(b))` of its last byte `b`.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- The depth of the tree over `n` leaves is `ceil(log_2(n))`, with 0 for no leaf. -/
theorem depthFor_eq_clog (n : Nat) : depthFor n = Nat.clog 2 n :=
  -- Both are the least depth whose `2^d` leaves hold `n`.
  Nat.le_antisymm (depthFor_le_of_le_two_pow (Nat.le_pow_clog (by decide) n))
    (Nat.clog_le_of_le_pow (le_two_pow_depthFor n))

/-- The highest set bit of a byte `b` is at `floor(log_2(b))`, with 0 for the zero byte. -/
theorem highestBit_eq_log (byte : UInt8) : highestBit byte = Nat.log 2 byte.toNat := by
  -- A byte takes 256 values, and the kernel evaluates both sides on each.
  cases byte with
  | ofBitVec byte =>
    cases byte with
    | ofFin byte =>
      revert byte
      decide +kernel

end EthLib.Serialization.Ssz
