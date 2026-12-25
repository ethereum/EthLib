module

import Batteries.Data.BitVec.Lemmas

/-!
# `Base.Proofs.BitVec`

Facts about bit vectors that Lean core does not prove and that several hashes use.

A rotation by `n`, then by the width minus `n`, gives the vector back.

Two concatenations of the same widths are equal exactly when their parts are.
-/

@[expose] public section

namespace EthLib.Base

/-- Rotating left by `n`, then by `w - n`, gives the vector back, for `n < w`. -/
theorem rotateLeft_rotateLeft_sub {w n : Nat} (x : BitVec w) (hw : n < w) :
    (x.rotateLeft n).rotateLeft (w - n) = x := by
  -- A rotation by 0 and then by `w` moves no bit.
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · ext i hi
    simp [BitVec.getElem_rotateLeft, Nat.mod_self]
  -- For `0 < n`, a left rotation by `w - n` is a right rotation by `n`, which Batteries cancels.
  have left_eq_right : ∀ y : BitVec w, y.rotateLeft (w - n) = y.rotateRight n := by
    intro y
    ext i hi
    simp only [BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft,
      Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega : w - n < w)]
    grind
  rw [left_eq_right, BitVec.rotateRight_rotateLeft]

/-- Rotating right by `n`, then by `w - n`, gives the vector back, for `n < w`. -/
theorem rotateRight_rotateRight_sub {w n : Nat} (x : BitVec w) (hw : n < w) :
    (x.rotateRight n).rotateRight (w - n) = x := by
  -- A rotation by 0 and then by `w` moves no bit.
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · ext i hi
    simp [BitVec.getElem_rotateRight, Nat.mod_self, hi]
  -- For `0 < n`, a right rotation by `w - n` is a left rotation by `n`, which Batteries cancels.
  have right_eq_left : ∀ y : BitVec w, y.rotateRight (w - n) = y.rotateLeft n := by
    intro y
    ext i hi
    simp only [BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft,
      Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega : w - n < w)]
    grind
  rw [right_eq_left, BitVec.rotateLeft_rotateRight]

/-- Two concatenations of bit vectors of the same widths are equal exactly when their parts are. -/
theorem BitVec.append_inj_iff {w v : Nat} {a c : BitVec w} {b d : BitVec v} :
    a ++ b = c ++ d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · simpa [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' v w) h
  · simpa [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 v) h

end EthLib.Base
