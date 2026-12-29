module

public import EthLib.Execution.Proofs.Fees.BlobBaseFeeBound

/-!
# Fusaka blob-excess trajectory around the reserve threshold

Under EIP-7918 with constant blob gas and parent base fee, excess blob gas follows two regimes.

It grows linearly below the reserve threshold, crosses it, stays in a band, and drains from above.
-/

set_option autoImplicit false

namespace EthLib.Execution.Fees.BlobBaseFee

open EthLib.Base

@[expose] public section

/-- Iterated `calcExcessBlobGas` trajectory under constant blob gas used and parent base fee. -/
def excessBlobGasTrajectory (fork : Fork) (blobSchedule : BlobSchedule)
    (blobGasUsed parentBaseFeePerGas initial : Nat) : Nat → Nat
  | 0 => initial
  | n + 1 =>
      calcExcessBlobGas fork blobSchedule
        (excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial n)
        blobGasUsed parentBaseFeePerGas

end

private abbrev reserveSlope (blobSchedule : BlobSchedule) (blobGasUsed : Nat) : Nat :=
  blobGasUsed * (blobSchedule.max.toNat - blobSchedule.target.toNat) / blobSchedule.max.toNat

private theorem step_of_belowReserve {fork : Fork} {blobSchedule : BlobSchedule}
    (fusaka : .fusaka ≤ fork) {blobGasUsed parentBaseFeePerGas excess : Nat}
    (aboveTarget : GAS_PER_BLOB * blobSchedule.target.toNat ≤ excess + blobGasUsed)
    (below : BelowReserve blobSchedule excess parentBaseFeePerGas) :
    calcExcessBlobGas fork blobSchedule excess blobGasUsed parentBaseFeePerGas =
      excess + reserveSlope blobSchedule blobGasUsed :=
  calcExcessBlobGas_of_below fusaka aboveTarget below

private theorem step_of_not_belowReserve {fork : Fork} {blobSchedule : BlobSchedule}
    {blobGasUsed parentBaseFeePerGas excess : Nat}
    (notBelow : ¬ BelowReserve blobSchedule excess parentBaseFeePerGas) :
    calcExcessBlobGas fork blobSchedule excess blobGasUsed parentBaseFeePerGas =
      excess + blobGasUsed - GAS_PER_BLOB * blobSchedule.target.toNat :=
  calcExcessBlobGas_eq_sub fun h => notBelow h.2

private theorem trajectory_belowReserve_aux {fork : Fork} {blobSchedule : BlobSchedule}
    -- The fork is Fusaka or later.
    (fusaka : .fusaka ≤ fork) {blobGasUsed parentBaseFeePerGas initial : Nat}
    -- The initial sum reaches the target blob gas.
    (aboveTarget : GAS_PER_BLOB * blobSchedule.target.toNat ≤ initial + blobGasUsed) :
    -- For every step staying below the reserve price, the excess grows linearly from `initial`.
    ∀ n,
      (∀ m, m ≤ n →
        BelowReserve blobSchedule
          (excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial m)
          parentBaseFeePerGas) →
      excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial n =
        initial + n * reserveSlope blobSchedule blobGasUsed ∧
      initial ≤
        excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial n := by
  intro n
  induction n with
  | zero =>
      intro _
      exact ⟨by simp [excessBlobGasTrajectory], Nat.le_refl _⟩
  | succ n ih =>
      intro below
      obtain ⟨hEq, hLe⟩ := ih fun m hm => below m (Nat.le_succ_of_le hm)
      have hStep := step_of_belowReserve (blobGasUsed := blobGasUsed) fusaka (by omega)
        (below n (Nat.le_succ n))
      change calcExcessBlobGas fork blobSchedule _ blobGasUsed parentBaseFeePerGas = _ ∧
        initial ≤ calcExcessBlobGas fork blobSchedule _ blobGasUsed parentBaseFeePerGas
      rw [hStep, hEq, Nat.add_mul, Nat.one_mul]
      exact ⟨by omega, by omega⟩

private theorem least_witness {p : Nat → Prop} [DecidablePred p] :
    ∀ N, p N → ∃ n, p n ∧ ∀ m, m < n → ¬ p m := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
      intro hN
      by_cases h : ∃ m, m < N ∧ p m
      · obtain ⟨m, hm, hpm⟩ := h
        exact ih m hm hpm
      · exact ⟨N, hN, fun m hm hpm => h ⟨m, hm, hpm⟩⟩

public section

/-- While the trajectory stays below the reserve price, each block adds the reserve slope. -/
theorem excessBlobGasTrajectory_eq_of_belowReserve {fork : Fork} {blobSchedule : BlobSchedule}
    -- The fork is Fusaka or later.
    (fusaka : .fusaka ≤ fork)
    -- Constant blob gas used per block, parent base fee, and starting excess blob gas.
    {blobGasUsed parentBaseFeePerGas initial : Nat}
    -- The initial sum reaches the target blob gas.
    (aboveTarget : GAS_PER_BLOB * blobSchedule.target.toNat ≤ initial + blobGasUsed)
    -- Step index up to which the trajectory stays below the reserve price.
    (n : Nat)
    -- Every prefix value through step `n` stays below the reserve price.
    (below : ∀ m, m ≤ n →
      BelowReserve blobSchedule
        (excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial m)
        parentBaseFeePerGas) :
    -- The excess grows linearly by the reserve quotient slope.
    excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial n =
      initial + n * (blobGasUsed * (blobSchedule.max.toNat - blobSchedule.target.toNat) /
        blobSchedule.max.toNat) :=
  (trajectory_belowReserve_aux fusaka aboveTarget n below).1

/-- Above the reserve threshold under sub-target load, each block drains by the shortfall. -/
theorem excessBlobGasTrajectory_add_eq_of_not_belowReserve {fork : Fork}
    {blobSchedule : BlobSchedule}
    -- Constant blob gas used per block, parent base fee, and starting excess blob gas.
    {blobGasUsed parentBaseFeePerGas initial : Nat}
    -- Sub-target blob gas load.
    (subTarget : blobGasUsed ≤ GAS_PER_BLOB * blobSchedule.target.toNat)
    -- The target blob gas itself is below the reserve threshold.
    (targetBelow : BelowReserve blobSchedule (GAS_PER_BLOB * blobSchedule.target.toNat)
      parentBaseFeePerGas)
    -- Step index up to which the trajectory stays at or above the reserve price.
    (n : Nat)
    -- Every prefix value through step `n` stays at or above the reserve price.
    (notBelow : ∀ m, m ≤ n →
      ¬ BelowReserve blobSchedule
        (excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial m)
        parentBaseFeePerGas) :
    -- The excess decreases linearly by `targetGas - blobGasUsed` per step.
    excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial n +
        n * (GAS_PER_BLOB * blobSchedule.target.toNat - blobGasUsed) = initial := by
  obtain ⟨threshold, _, hThresh⟩ := exists_belowReserve_threshold blobSchedule parentBaseFeePerGas
  have hT : GAS_PER_BLOB * blobSchedule.target.toNat < threshold := (hThresh _).mp targetBelow
  induction n with
  | zero => simp [excessBlobGasTrajectory]
  | succ n ih =>
      have hPrev := ih fun m hm => notBelow m (Nat.le_succ_of_le hm)
      have hNotBelowN := notBelow n (Nat.le_succ n)
      have hGe : threshold ≤
          excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial n :=
        Nat.le_of_not_lt fun hlt => hNotBelowN ((hThresh _).mpr hlt)
      have hStep := step_of_not_belowReserve (fork := fork) (blobGasUsed := blobGasUsed) hNotBelowN
      change calcExcessBlobGas fork blobSchedule _ blobGasUsed parentBaseFeePerGas + _ = initial
      rw [hStep, Nat.add_mul, Nat.one_mul]
      omega

/-- Above the reserve threshold under at-least-target load, each block adds the surplus. -/
theorem excessBlobGasTrajectory_eq_of_not_belowReserve {fork : Fork}
    {blobSchedule : BlobSchedule}
    -- Constant blob gas used per block, parent base fee, and starting excess blob gas.
    {blobGasUsed parentBaseFeePerGas initial : Nat}
    -- At-least-target blob gas load.
    (superTarget : GAS_PER_BLOB * blobSchedule.target.toNat ≤ blobGasUsed)
    -- Step index up to which the trajectory stays at or above the reserve price.
    (n : Nat)
    -- Every prefix value through step `n` stays at or above the reserve price.
    (notBelow : ∀ m, m ≤ n →
      ¬ BelowReserve blobSchedule
        (excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial m)
        parentBaseFeePerGas) :
    -- The excess grows linearly by `blobGasUsed - targetGas` per step.
    excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial n =
      initial + n * (blobGasUsed - GAS_PER_BLOB * blobSchedule.target.toNat) := by
  induction n with
  | zero => simp [excessBlobGasTrajectory]
  | succ n ih =>
      have hPrev := ih fun m hm => notBelow m (Nat.le_succ_of_le hm)
      have hStep := step_of_not_belowReserve (fork := fork) (blobGasUsed := blobGasUsed)
        (notBelow n (Nat.le_succ n))
      change calcExcessBlobGas fork blobSchedule _ blobGasUsed parentBaseFeePerGas = _
      rw [hStep, hPrev, Nat.add_mul, Nat.one_mul]
      omega

/-- Starting below the reserve threshold with positive slope, the trajectory crosses and stays near.

After the least crossing step, every value is zero or stays within one step of the threshold. -/
theorem exists_crossing_excessBlobGasTrajectory {fork : Fork} {blobSchedule : BlobSchedule}
    -- The fork is Fusaka or later.
    (fusaka : .fusaka ≤ fork)
    -- Constant blob gas used per block, parent base fee, starting excess, and reserve threshold.
    {blobGasUsed parentBaseFeePerGas initial threshold : Nat}
    -- The reserve predicate holds strictly below `threshold`.
    (hThresh : ∀ excess, BelowReserve blobSchedule excess parentBaseFeePerGas ↔ excess < threshold)
    -- Positive reserve-regime slope.
    (slopePos : 0 < blobGasUsed * (blobSchedule.max.toNat - blobSchedule.target.toNat) /
      blobSchedule.max.toNat)
    -- Sub-target blob gas load.
    (subTarget : blobGasUsed < GAS_PER_BLOB * blobSchedule.target.toNat)
    -- The initial sum reaches the target blob gas.
    (aboveTarget : GAS_PER_BLOB * blobSchedule.target.toNat ≤ initial + blobGasUsed)
    -- The trajectory starts below the reserve threshold.
    (startBelow : initial < threshold) :
    -- The trajectory and its reserve-regime slope.
    let E := excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial
    let slope := blobGasUsed * (blobSchedule.max.toNat - blobSchedule.target.toNat) /
      blobSchedule.max.toNat
    -- There is a least step at which the trajectory leaves the reserve regime.
    ∃ crossingStep,
      (∀ m, m < crossingStep → BelowReserve blobSchedule (E m) parentBaseFeePerGas) ∧
      ¬ BelowReserve blobSchedule (E crossingStep) parentBaseFeePerGas ∧
      E crossingStep = initial + crossingStep * slope ∧
      -- After crossing, every value is zero or stays within one step of the reserve threshold.
      ∀ n, crossingStep ≤ n →
        (E n = 0 ∨ threshold - (GAS_PER_BLOB * blobSchedule.target.toNat - blobGasUsed) ≤ E n) ∧
        E n < threshold + slope := by
  intro E slope
  have hRes := trajectory_belowReserve_aux (fork := fork) (blobSchedule := blobSchedule)
    (blobGasUsed := blobGasUsed) (parentBaseFeePerGas := parentBaseFeePerGas)
    (initial := initial) fusaka aboveTarget
  have hKey : ∀ n, (∃ m, m ≤ n ∧ ¬ BelowReserve blobSchedule (E m) parentBaseFeePerGas) ∨
      E n = initial + n * slope := by
    intro n
    induction n with
    | zero =>
        by_cases h0 : BelowReserve blobSchedule (E 0) parentBaseFeePerGas
        · exact .inr (by simp [E, excessBlobGasTrajectory])
        · exact .inl ⟨0, Nat.le_refl 0, h0⟩
    | succ n ih =>
        rcases ih with ⟨m, hm, hnm⟩ | hEq
        · exact .inl ⟨m, Nat.le_succ_of_le hm, hnm⟩
        · by_cases hnb : BelowReserve blobSchedule (E n) parentBaseFeePerGas
          · right
            have hStep := step_of_belowReserve (blobGasUsed := blobGasUsed) fusaka (by omega) hnb
            change calcExcessBlobGas fork blobSchedule (E n) blobGasUsed parentBaseFeePerGas = _
            rw [hStep, hEq, Nat.add_mul, Nat.one_mul]
            dsimp only [slope, reserveSlope]
            omega
          · exact .inl ⟨n, Nat.le_succ n, hnb⟩
  have hEsc : ∃ N, ¬ BelowReserve blobSchedule (E N) parentBaseFeePerGas := by
    rcases hKey threshold with ⟨m, _, hnm⟩ | hEq
    · exact ⟨m, hnm⟩
    · refine ⟨threshold, fun hBelow => ?_⟩
      have hLt : E threshold < threshold := (hThresh _).mp hBelow
      have hMul : threshold ≤ threshold * slope := Nat.le_mul_of_pos_right threshold slopePos
      omega
  obtain ⟨N, hN⟩ := hEsc
  obtain ⟨n1, hn1, hMin⟩ :=
    least_witness (p := fun x => ¬ BelowReserve blobSchedule (E x) parentBaseFeePerGas) N hN
  have hBefore : ∀ m, m < n1 → BelowReserve blobSchedule (E m) parentBaseFeePerGas := fun m hm =>
    Decidable.byContradiction fun h => hMin m hm h
  have hPos : 0 < n1 := by
    rcases Nat.eq_zero_or_pos n1 with rfl | hpos
    · exact absurd ((hThresh initial).mpr startBelow) hn1
    · exact hpos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPos)
  have hBelowM : ∀ j, j ≤ m → BelowReserve blobSchedule (E j) parentBaseFeePerGas :=
    fun j hj => hBefore j (by omega)
  have hStepM : E n1 = E m + slope := by
    rw [hm]
    have hLe := (hRes m hBelowM).2
    exact step_of_belowReserve (blobGasUsed := blobGasUsed) fusaka (by omega)
      (hBelowM m (Nat.le_refl m))
  have hCrossEq : E n1 = initial + n1 * slope := by
    have hEqM : E m = initial + m * slope := (hRes m hBelowM).1
    rw [hStepM, hEqM, hm, Nat.succ_mul]
    omega
  refine ⟨n1, hBefore, hn1, hCrossEq, ?_⟩
  have hBand : ∀ d,
      (E (n1 + d) = 0 ∨
        threshold - (GAS_PER_BLOB * blobSchedule.target.toNat - blobGasUsed) ≤ E (n1 + d)) ∧
      E (n1 + d) < threshold + slope := by
    intro d
    induction d with
    | zero =>
        have hLtM : E m < threshold := (hThresh _).mp (hBelowM m (Nat.le_refl m))
        have hGeN1 : threshold ≤ E n1 :=
          Nat.le_of_not_lt fun hlt => hn1 ((hThresh _).mpr hlt)
        rw [Nat.add_zero]
        exact ⟨.inr (by omega), by rw [hStepM]; omega⟩
    | succ d ih =>
        obtain ⟨ihLow, ihUp⟩ := ih
        have hNext : E (n1 + (d + 1)) =
            calcExcessBlobGas fork blobSchedule (E (n1 + d)) blobGasUsed parentBaseFeePerGas := by
          rw [show n1 + (d + 1) = (n1 + d) + 1 by omega]
          rfl
        rw [hNext]
        by_cases hLt : E (n1 + d) + blobGasUsed < GAS_PER_BLOB * blobSchedule.target.toNat
        · rw [calcExcessBlobGas_of_lt parentBaseFeePerGas hLt]
          exact ⟨.inl rfl, by omega⟩
        · by_cases hb : BelowReserve blobSchedule (E (n1 + d)) parentBaseFeePerGas
          · rw [step_of_belowReserve (blobGasUsed := blobGasUsed) fusaka (by omega) hb]
            have hEx : E (n1 + d) < threshold := (hThresh _).mp hb
            dsimp only [slope, reserveSlope] at *
            rcases ihLow with h0 | hGe
            · exact ⟨.inr (by omega), by omega⟩
            · exact ⟨.inr (by omega), by omega⟩
          · rw [step_of_not_belowReserve hb]
            have hGe : threshold ≤ E (n1 + d) :=
              Nat.le_of_not_lt fun hlt => hb ((hThresh _).mpr hlt)
            exact ⟨.inr (by omega), by omega⟩
  intro n hn
  have h := hBand (n - n1)
  rwa [show n1 + (n - n1) = n by omega] at h

/-- Starting at or above the reserve threshold under sub-target load, excess drains below it. -/
theorem exists_belowReserve_excessBlobGasTrajectory {fork : Fork} {blobSchedule : BlobSchedule}
    -- Constant blob gas used per block, parent base fee, starting excess, and reserve threshold.
    {blobGasUsed parentBaseFeePerGas initial threshold : Nat}
    -- The reserve predicate holds strictly below `threshold`.
    (hThresh : ∀ excess, BelowReserve blobSchedule excess parentBaseFeePerGas ↔ excess < threshold)
    -- Zero excess is below the reserve price.
    (zeroBelow : BelowReserve blobSchedule 0 parentBaseFeePerGas)
    -- Sub-target blob gas load.
    (subTarget : blobGasUsed < GAS_PER_BLOB * blobSchedule.target.toNat)
    -- The trajectory starts at or above the reserve threshold.
    (startAbove : threshold ≤ initial) :
    -- Some step reaches an excess strictly below the reserve threshold.
    ∃ n, excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial n <
      threshold := by
  let E := excessBlobGasTrajectory fork blobSchedule blobGasUsed parentBaseFeePerGas initial
  have hThreshPos : 0 < threshold := (hThresh 0).mp zeroBelow
  have hKey : ∀ n, (∃ m, m ≤ n ∧ E m < threshold) ∨
      E n + n * (GAS_PER_BLOB * blobSchedule.target.toNat - blobGasUsed) = initial := by
    intro n
    induction n with
    | zero =>
        by_cases h0 : E 0 < threshold
        · exact .inl ⟨0, Nat.le_refl 0, h0⟩
        · exact .inr (by simp [E, excessBlobGasTrajectory])
    | succ n ih =>
        rcases ih with ⟨m, hm, hlm⟩ | hEq
        · exact .inl ⟨m, Nat.le_succ_of_le hm, hlm⟩
        · by_cases hnb : BelowReserve blobSchedule (E n) parentBaseFeePerGas
          · exact .inl ⟨n, Nat.le_succ n, (hThresh _).mp hnb⟩
          · by_cases hLt : E n + blobGasUsed < GAS_PER_BLOB * blobSchedule.target.toNat
            · refine .inl ⟨n + 1, Nat.le_refl _, ?_⟩
              change calcExcessBlobGas fork blobSchedule (E n) blobGasUsed parentBaseFeePerGas <
                threshold
              rw [calcExcessBlobGas_of_lt parentBaseFeePerGas hLt]
              exact hThreshPos
            · right
              have hStep := step_of_not_belowReserve (fork := fork) (blobGasUsed := blobGasUsed) hnb
              have hGe : threshold ≤ E n :=
                Nat.le_of_not_lt fun hlt => hnb ((hThresh _).mpr hlt)
              change calcExcessBlobGas fork blobSchedule (E n) blobGasUsed parentBaseFeePerGas +
                _ = initial
              rw [hStep, Nat.add_mul, Nat.one_mul]
              omega
  rcases hKey (initial - threshold + 1) with ⟨m, _, hlm⟩ | hEq
  · exact ⟨m, hlm⟩
  · refine ⟨initial - threshold + 1, ?_⟩
    have hMul : initial - threshold + 1 ≤
        (initial - threshold + 1) * (GAS_PER_BLOB * blobSchedule.target.toNat - blobGasUsed) :=
      Nat.le_mul_of_pos_right _ (by omega)
    change E (initial - threshold + 1) < threshold
    omega

end

end EthLib.Execution.Fees.BlobBaseFee
