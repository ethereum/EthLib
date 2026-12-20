module


/-!
# `Base.ChainConfig.BlobSchedule`

The blob parameters of a fork, and how three numbers become them.
-/

@[expose] public section

namespace EthLib.Base

/-- The blob gas of one blob, from [EIP-4844][eip-4844].

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters -/
def GAS_PER_BLOB : Nat := 2 ^ 17

/-- The blob parameters of a fork, or of a change that a chain configures.

[EIP-7892][eip-7892] makes them chain configuration, changeable at any activation.

[EIP-7840][eip-7840] names them in a client's configuration file.

[eip-7840]: https://eips.ethereum.org/EIPS/eip-7840#specification
[eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#blob-schedule-configuration -/
structure BlobSchedule where
  /-- The blobs per block that the fee aims for, 64-bit as in [EIP-7892][eip-7892].

  [eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#blob-base-fee-computations -/
  target : UInt64
  /-- The most blobs a block may carry, 64-bit as in [EIP-7892][eip-7892].

  [eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#blob-base-fee-computations -/
  max : UInt64
  /-- The update fraction `F`, unbounded as in [EIP-7892][eip-7892].

  The blob base fee is about `min_fee * e^(excess / F)`.

  [eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#blob-base-fee-computations -/
  baseFeeUpdateFraction : Nat
  /-- The target is at most the maximum, so `max - target` never truncates. -/
  target_le_max : target ≤ max := by decide
  /-- The maximum is positive, so the reserve price rule never divides by 0. -/
  max_pos : 0 < max := by decide
  /-- The blob gas of a full block fits the 64-bit header field of [EIP-4844][eip-4844].

  So the blob gas of the target and of the maximum never overflows 64 bits.

  EIP-7892 does not state this bound: EthLib adds it, and SOUNDNESS.md records it.

  [eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#header-extension -/
  maxBlobGas_lt : GAS_PER_BLOB * max.toNat < 2 ^ 64 := by decide
  /-- The update fraction is positive, so the exponential never divides by 0. -/
  baseFeeUpdateFraction_pos : 0 < baseFeeUpdateFraction := by decide
  deriving Repr, DecidableEq

/-- The bound of a blob schedule that three numbers break. -/
inductive BlobScheduleError where
  /-- The target is above the maximum. -/
  | targetAboveMax
  /-- The maximum is 0. -/
  | maxZero
  /-- The blob gas of the maximum reaches `2^64`. -/
  | maxBlobGasOverflow
  /-- The update fraction is 0. -/
  | fractionZero
  deriving DecidableEq, Repr

/-- The blob schedule of three numbers, or the first of its bounds that they break. -/
def BlobSchedule.ofNat (target max baseFeeUpdateFraction : Nat) :
    Except BlobScheduleError BlobSchedule :=
  -- Refuse the first bound broken, in the order of the fields of a blob schedule.
  if h₁ : max < target then .error .targetAboveMax else
  if h₂ : max = 0 then .error .maxZero else
  if h₃ : 2 ^ 64 ≤ GAS_PER_BLOB * max then .error .maxBlobGasOverflow else
  if h₄ : baseFeeUpdateFraction = 0 then .error .fractionZero else
  -- The four bounds, as the fields of a blob schedule state them.
  have target_le_max : target ≤ max := Nat.le_of_not_lt h₁
  have max_pos : 0 < max := Nat.pos_of_ne_zero h₂
  have maxBlobGas_lt : GAS_PER_BLOB * max < 2 ^ 64 := Nat.lt_of_not_le h₃
  have fraction_pos : 0 < baseFeeUpdateFraction := Nat.pos_of_ne_zero h₄
  -- The maximum is below `2^64`, since `2^17 * max` already is.
  have hmax : max < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left max (by decide)) maxBlobGas_lt
  -- So the maximum keeps its value in 64 bits.
  have toNat_max : (UInt64.ofNat max).toNat = max := UInt64.toNat_ofNat_of_lt' hmax
  -- The target is at most the maximum, so it keeps its value too.
  have toNat_target : (UInt64.ofNat target).toNat = target :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt target_le_max hmax)
  .ok {
    -- Both counts become 64-bit integers without loss.
    target := .ofNat target
    max := .ofNat max
    -- The update fraction stays unbounded.
    baseFeeUpdateFraction
    -- Each bound on the 64-bit counts is the checked bound on the numbers.
    target_le_max := by rw [UInt64.le_iff_toNat_le, toNat_target, toNat_max]; exact target_le_max
    max_pos := by rw [UInt64.lt_iff_toNat_lt, toNat_max]; exact max_pos
    maxBlobGas_lt := by rw [toNat_max]; exact maxBlobGas_lt
    baseFeeUpdateFraction_pos := fraction_pos }

end EthLib.Base
