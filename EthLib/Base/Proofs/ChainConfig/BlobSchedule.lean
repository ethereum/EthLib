module

public import EthLib.Base.ChainConfig.BlobSchedule

/-!
# Proofs: building a blob schedule from three numbers

Three numbers build a blob schedule exactly when they meet its bounds.

Otherwise the error names the first bound that they break.

A built blob schedule holds the three numbers, and the numbers of a blob schedule build it back.
-/

@[expose] public section

namespace EthLib.Base

namespace BlobSchedule

/-- Three numbers build a blob schedule exactly when they meet its four bounds. -/
theorem ofNat_isOk_iff (target max fraction : Nat) :
    (ofNat target max fraction).isOk ↔
      target ≤ max ∧ 0 < max ∧ GAS_PER_BLOB * max < 2 ^ 64 ∧ 0 < fraction := by
  unfold ofNat
  repeat' split
  all_goals simp_all [Except.isOk, Except.toBool]
  all_goals omega

/-- A target above the maximum is the first bound broken. -/
theorem ofNat_eq_targetAboveMax_iff (target max fraction : Nat) :
    ofNat target max fraction = .error .targetAboveMax ↔ max < target := by
  unfold ofNat
  repeat' split
  all_goals simp_all

/-- A maximum of 0, with a target of 0, breaks the bound on the maximum. -/
theorem ofNat_eq_maxZero_iff (target max fraction : Nat) :
    ofNat target max fraction = .error .maxZero ↔ target = 0 ∧ max = 0 := by
  unfold ofNat
  repeat' split
  all_goals simp_all
  all_goals omega

/-- A positive maximum at least the target, whose blob gas reaches `2^64`, breaks that bound. -/
theorem ofNat_eq_maxBlobGasOverflow_iff (target max fraction : Nat) :
    ofNat target max fraction = .error .maxBlobGasOverflow ↔
      target ≤ max ∧ 0 < max ∧ 2 ^ 64 ≤ GAS_PER_BLOB * max := by
  unfold ofNat
  repeat' split
  all_goals simp_all
  all_goals omega

/-- Numbers that meet the bounds on the counts break the bound on the fraction when it is 0. -/
theorem ofNat_eq_fractionZero_iff (target max fraction : Nat) :
    ofNat target max fraction = .error .fractionZero ↔
      target ≤ max ∧ 0 < max ∧ GAS_PER_BLOB * max < 2 ^ 64 ∧ fraction = 0 := by
  unfold ofNat
  repeat' split
  all_goals simp_all
  all_goals omega

/-- The numbers of a built blob schedule, below `2^64` by the bound on the maximum's blob gas. -/
private theorem ofNat_numbers {target max fraction : Nat} {s : BlobSchedule}
    (h : ofNat target max fraction = .ok s) :
    s.target.toNat = target ∧ s.max.toNat = max ∧ s.baseFeeUpdateFraction = fraction := by
  unfold ofNat at h
  -- Only the branch where all four bounds hold builds a blob schedule.
  repeat' split at h
  all_goals try cases h
  next h₁ _ h₃ _ =>
  -- The bound on the blob gas of the maximum keeps both numbers below `2^64`.
  have hmax : max < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left max (by decide)) (Nat.lt_of_not_le h₃)
  exact ⟨UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.le_of_not_lt h₁) hmax),
    UInt64.toNat_ofNat_of_lt' hmax, rfl⟩

/-- A blob schedule built from three numbers has the first as its target. -/
theorem target_toNat_of_ofNat {target max fraction : Nat} {s : BlobSchedule}
    (h : ofNat target max fraction = .ok s) : s.target.toNat = target :=
  (ofNat_numbers h).1

/-- A blob schedule built from three numbers has the second as its maximum. -/
theorem max_toNat_of_ofNat {target max fraction : Nat} {s : BlobSchedule}
    (h : ofNat target max fraction = .ok s) : s.max.toNat = max :=
  (ofNat_numbers h).2.1

/-- A blob schedule built from three numbers has the third as its update fraction. -/
theorem baseFeeUpdateFraction_of_ofNat {target max fraction : Nat} {s : BlobSchedule}
    (h : ofNat target max fraction = .ok s) : s.baseFeeUpdateFraction = fraction :=
  (ofNat_numbers h).2.2

/-- The numbers of a blob schedule build that blob schedule back. -/
theorem ofNat_toNat (s : BlobSchedule) :
    ofNat s.target.toNat s.max.toNat s.baseFeeUpdateFraction = .ok s := by
  -- No guard refuses the numbers of a blob schedule, since each bound is a field.
  have h₁ : ¬ s.max.toNat < s.target.toNat :=
    Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp s.target_le_max)
  have h₂ : s.max.toNat ≠ 0 := Nat.pos_iff_ne_zero.mp (UInt64.lt_iff_toNat_lt.mp s.max_pos)
  have h₃ : ¬ 2 ^ 64 ≤ GAS_PER_BLOB * s.max.toNat := Nat.not_le.mpr s.maxBlobGas_lt
  have h₄ : s.baseFeeUpdateFraction ≠ 0 := Nat.pos_iff_ne_zero.mp s.baseFeeUpdateFraction_pos
  simp [ofNat, h₁, h₂, h₃, h₄]

end BlobSchedule

end EthLib.Base
