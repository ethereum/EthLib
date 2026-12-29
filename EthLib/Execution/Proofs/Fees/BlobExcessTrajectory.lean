module

public import EthLib.Execution.Proofs.Fees.BlobBaseFee
public import Mathlib.Logic.Function.Iterate

/-!
# Proofs: the excess blob gas over many blocks, around the EIP-7918 reserve

These results repeat the excess update ([EIP-7918][eip-7918]) with the same blob gas used and
parent base fee in each block.

Write `T` for the target blob gas and `u` for the blob gas used.

Write `s` for the slope `u * (max - target) / max`.

- From Fusaka, below the reserve price and from the target, each block adds `s`.
- At every fork, at or above the reserve price, each block adds `u - T`, or takes off `T - u`.
- From Fusaka, under the target with a positive `s`, the excess climbs to the reserve threshold.
  It crosses it at a known block, and then stays near it or drops to 0.
- At every fork, under the target, the excess falls below the threshold within a known bound.

The reserve holds exactly below some threshold under every blob schedule, as the bound proofs show.

[eip-7918]: https://eips.ethereum.org/EIPS/eip-7918#specification
-/

@[expose] public section

namespace EthLib.Execution.Fees.BlobBaseFee

open EthLib.Base

variable {fork : Fork} {blobSchedule : BlobSchedule} {blobGasUsed parentBaseFeePerGas initial : Nat}

/-- Below the reserve price, from Fusaka and from the target, each block adds the reserve slope. -/
theorem iterate_calcExcessBlobGas_of_below
    -- The fork is Fusaka or later.
    (fusaka : fork ≥ .fusaka)
    -- The first excess plus the blob gas used is at least the target blob gas.
    (aboveTarget : GAS_PER_BLOB * blobSchedule.target.toNat ≤ initial + blobGasUsed)
    -- The number of blocks.
    (n : Nat)
    -- Each of the first `n` excesses is below the reserve price.
    (below : ∀ m < n, BelowReserve blobSchedule
      ((calcExcessBlobGas fork blobSchedule · blobGasUsed parentBaseFeePerGas)^[m] initial)
      parentBaseFeePerGas) :
    -- The excess after `n` blocks is the first excess plus `n * (u * (max - target) / max)`.
    (calcExcessBlobGas fork blobSchedule · blobGasUsed parentBaseFeePerGas)^[n] initial =
      initial + n * (blobGasUsed * (blobSchedule.max.toNat - blobSchedule.target.toNat) /
        blobSchedule.max.toNat) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have previous := ih fun m lt => below m (by omega)
      have belowN := below n (by omega)
      rw [previous] at belowN
      rw [Function.iterate_succ_apply', previous,
        calcExcessBlobGas_of_below fusaka (by omega) belowN, Nat.succ_mul]
      omega

/-- At or above the reserve price and at most at the target, each block takes off `T - u`. -/
theorem iterate_calcExcessBlobGas_of_not_below_of_le
    -- The blob gas used is at most the target blob gas.
    (atMostTarget : blobGasUsed ≤ GAS_PER_BLOB * blobSchedule.target.toNat)
    -- The number of blocks.
    (n : Nat)
    -- None of the first `n` excesses is below the reserve price.
    (notBelow : ∀ m < n, ¬ BelowReserve blobSchedule
      ((calcExcessBlobGas fork blobSchedule · blobGasUsed parentBaseFeePerGas)^[m] initial)
      parentBaseFeePerGas) :
    -- The excess after `n` blocks is the first excess minus `n * (T - u)`, at least 0.
    (calcExcessBlobGas fork blobSchedule · blobGasUsed parentBaseFeePerGas)^[n] initial =
      initial - n * (GAS_PER_BLOB * blobSchedule.target.toNat - blobGasUsed) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have notBelowN := notBelow n (by omega)
      rw [Function.iterate_succ_apply', calcExcessBlobGas_eq_sub fun h => notBelowN h.2,
        ih fun m lt => notBelow m (by omega), Nat.succ_mul]
      omega

/-- At or above the reserve price and at least at the target, each block adds `u - T`.

The excess never falls, so it stays at or above the reserve price. -/
theorem iterate_calcExcessBlobGas_of_not_below_of_ge
    -- The blob gas used is at least the target blob gas.
    (atLeastTarget : GAS_PER_BLOB * blobSchedule.target.toNat ≤ blobGasUsed)
    -- The first excess is at or above the reserve price.
    (notBelow : ¬ BelowReserve blobSchedule initial parentBaseFeePerGas)
    -- The number of blocks.
    (n : Nat) :
    -- The excess after `n` blocks is the first excess plus `n * (u - T)`.
    (calcExcessBlobGas fork blobSchedule · blobGasUsed parentBaseFeePerGas)^[n] initial =
      initial + n * (blobGasUsed - GAS_PER_BLOB * blobSchedule.target.toNat) := by
  induction n with
  | zero => simp
  | succ n ih =>
      -- The excess after `n` blocks is at least the first, so the reserve still fails.
      have notBelowN : ¬ BelowReserve blobSchedule
          ((calcExcessBlobGas fork blobSchedule · blobGasUsed parentBaseFeePerGas)^[n] initial)
          parentBaseFeePerGas :=
        fun below => notBelow (belowReserve_of_le (by rw [ih]; omega) below)
      rw [Function.iterate_succ_apply', calcExcessBlobGas_eq_sub fun h => notBelowN h.2, ih,
        Nat.succ_mul]
      omega

/-- Under the target, an excess below the reserve threshold climbs to it, crosses, and stays near.

The crossing block is `⌈(threshold - initial) / s⌉`, for `s = u * (max - target) / max`.

From there on, the excess is within `T - u` below and `s` above the threshold, or is 0. -/
theorem iterate_calcExcessBlobGas_crossing
    -- The fork is Fusaka or later.
    (fusaka : fork ≥ .fusaka)
    -- The reserve threshold.
    {threshold : Nat}
    -- The reserve condition holds exactly below the threshold.
    (belowIff : ∀ excess,
      BelowReserve blobSchedule excess parentBaseFeePerGas ↔ excess < threshold)
    -- The slope below the reserve price is positive.
    (slopePos : 0 < blobGasUsed * (blobSchedule.max.toNat - blobSchedule.target.toNat) /
      blobSchedule.max.toNat)
    -- The blob gas used is below the target blob gas.
    (belowTarget : blobGasUsed < GAS_PER_BLOB * blobSchedule.target.toNat)
    -- The first excess plus the blob gas used is at least the target blob gas.
    (aboveTarget : GAS_PER_BLOB * blobSchedule.target.toNat ≤ initial + blobGasUsed)
    -- The first excess is below the threshold.
    (startBelow : initial < threshold) :
    -- The excess after `n` blocks.
    let excess := fun n =>
      (calcExcessBlobGas fork blobSchedule · blobGasUsed parentBaseFeePerGas)^[n] initial
    -- The slope below the reserve price.
    let slope := blobGasUsed * (blobSchedule.max.toNat - blobSchedule.target.toNat) /
      blobSchedule.max.toNat
    -- The crossing block, `⌈(threshold - initial) / slope⌉`.
    let crossing := (threshold - initial + slope - 1) / slope
    -- Every excess before the crossing block is below the reserve price.
    (∀ m < crossing, BelowReserve blobSchedule (excess m) parentBaseFeePerGas) ∧
      -- The excess at the crossing block is the first excess plus `crossing * slope`.
      excess crossing = initial + crossing * slope ∧
      -- The excess at the crossing block is at or above the reserve price.
      ¬ BelowReserve blobSchedule (excess crossing) parentBaseFeePerGas ∧
      -- From the crossing block on, the excess is 0 or at least the threshold minus `T - u`.
      ∀ n ≥ crossing,
        (excess n = 0 ∨
          threshold - (GAS_PER_BLOB * blobSchedule.target.toNat - blobGasUsed) ≤ excess n) ∧
        -- It is also below the threshold plus one slope.
        excess n < threshold + slope := by
  intro excess slope crossing
  have slopePos : 0 < slope := slopePos
  -- A block is before the crossing block iff the line `initial + m * slope` is below the threshold.
  have beforeIff : ∀ m, m < crossing ↔ initial + m * slope < threshold := fun m => by
    change m + 1 ≤ (threshold - initial + slope - 1) / slope ↔ _
    rw [Nat.le_div_iff_mul_le slopePos, Nat.succ_mul]
    omega
  -- Before the crossing block the excess follows the line, so it is below the threshold.
  have below : ∀ m < crossing, BelowReserve blobSchedule (excess m) parentBaseFeePerGas := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
        intro lt
        rw [belowIff, show excess m = initial + m * slope from
          iterate_calcExcessBlobGas_of_below fusaka aboveTarget m fun j lt' => ih j lt' (by omega)]
        exact (beforeIff m).mp lt
  have atCrossing : excess crossing = initial + crossing * slope :=
    iterate_calcExcessBlobGas_of_below fusaka aboveTarget crossing below
  have notBelow : ¬ BelowReserve blobSchedule (excess crossing) parentBaseFeePerGas := by
    rw [belowIff, atCrossing]
    exact fun lt => Nat.lt_irrefl _ ((beforeIff crossing).mpr lt)
  refine ⟨below, atCrossing, notBelow, ?_⟩
  -- The first excess is below the threshold, so the crossing block is not the first.
  obtain ⟨last, lastEq⟩ : ∃ last, crossing = last + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ((beforeIff 0).mpr (by omega)))
  have lastLt := (beforeIff last).mp (by omega)
  have crossingGe : threshold ≤ initial + crossing * slope :=
    Nat.le_of_not_lt fun lt => Nat.lt_irrefl _ ((beforeIff crossing).mpr lt)
  rw [lastEq, Nat.succ_mul] at crossingGe
  -- The band holds at the crossing block and is kept by each later block.
  have band : ∀ d,
      (excess (crossing + d) = 0 ∨ threshold -
        (GAS_PER_BLOB * blobSchedule.target.toNat - blobGasUsed) ≤ excess (crossing + d)) ∧
      excess (crossing + d) < threshold + slope := by
    intro d
    induction d with
    | zero =>
        rw [Nat.add_zero, atCrossing, lastEq, Nat.succ_mul]
        exact ⟨.inr (by omega), by omega⟩
    | succ d ih =>
        have next : excess (crossing + (d + 1)) = calcExcessBlobGas fork blobSchedule
            (excess (crossing + d)) blobGasUsed parentBaseFeePerGas :=
          Function.iterate_succ_apply' _ _ _
        rw [next]
        obtain ⟨low, high⟩ := ih
        by_cases lt : excess (crossing + d) + blobGasUsed <
            GAS_PER_BLOB * blobSchedule.target.toNat
        · -- Below the target the excess drops to 0.
          rw [calcExcessBlobGas_of_lt parentBaseFeePerGas lt]
          exact ⟨.inl rfl, by omega⟩
        · by_cases below : BelowReserve blobSchedule (excess (crossing + d)) parentBaseFeePerGas
          · -- Below the threshold the excess climbs one slope.
            have belowThreshold := (belowIff _).mp below
            have step : calcExcessBlobGas fork blobSchedule (excess (crossing + d)) blobGasUsed
                parentBaseFeePerGas = excess (crossing + d) + slope :=
              calcExcessBlobGas_of_below fusaka (by omega) below
            rw [step]
            rcases low with zero | low <;> exact ⟨.inr (by omega), by omega⟩
          · -- At or above the threshold the excess falls by `T - u`.
            have atLeast := Nat.le_of_not_lt fun lt => below ((belowIff _).mpr lt)
            rw [calcExcessBlobGas_eq_sub fun h => below h.2]
            exact ⟨.inr (by omega), by omega⟩
  intro n le
  have := band (n - crossing)
  rwa [show crossing + (n - crossing) = n by omega] at this

/-- Under the target, the excess falls below the reserve threshold within a known number of blocks.

That number is `(initial - threshold) / (T - u) + 1`. -/
theorem exists_le_iterate_calcExcessBlobGas_lt
    -- The reserve threshold.
    {threshold : Nat}
    -- The reserve condition holds exactly below the threshold.
    (belowIff : ∀ excess,
      BelowReserve blobSchedule excess parentBaseFeePerGas ↔ excess < threshold)
    -- The parent execution base fee is above 16 wei, so the reserve holds at an excess of 0.
    (baseFeeGt : 16 < parentBaseFeePerGas)
    -- The blob gas used is below the target blob gas.
    (belowTarget : blobGasUsed < GAS_PER_BLOB * blobSchedule.target.toNat) :
    -- Within `(initial - threshold) / (T - u) + 1` blocks, the excess is below the threshold.
    ∃ n ≤ (initial - threshold) / (GAS_PER_BLOB * blobSchedule.target.toNat - blobGasUsed) + 1,
      (calcExcessBlobGas fork blobSchedule · blobGasUsed parentBaseFeePerGas)^[n] initial <
        threshold := by
  have thresholdPos : 0 < threshold := by
    rw [← belowIff, belowReserve_iff, getBaseFeePerBlobGas_zero, MIN_BASE_FEE_PER_BLOB_GAS]
    omega
  by_cases early : ∃ m < (initial - threshold) /
      (GAS_PER_BLOB * blobSchedule.target.toNat - blobGasUsed) + 1, BelowReserve blobSchedule
        ((calcExcessBlobGas fork blobSchedule · blobGasUsed parentBaseFeePerGas)^[m] initial)
        parentBaseFeePerGas
  · obtain ⟨m, lt, below⟩ := early
    exact ⟨m, Nat.le_of_lt lt, (belowIff _).mp below⟩
  · -- Otherwise every block takes off `T - u`, which passes the gap to the threshold.
    refine ⟨_, Nat.le_refl _, ?_⟩
    rw [iterate_calcExcessBlobGas_of_not_below_of_le (Nat.le_of_lt belowTarget) _
      fun m lt below => early ⟨m, lt, below⟩, Nat.succ_mul]
    have := Nat.div_add_mod' (initial - threshold)
      (GAS_PER_BLOB * blobSchedule.target.toNat - blobGasUsed)
    have := Nat.mod_lt (initial - threshold)
      (show 0 < GAS_PER_BLOB * blobSchedule.target.toNat - blobGasUsed by omega)
    omega

end EthLib.Execution.Fees.BlobBaseFee
