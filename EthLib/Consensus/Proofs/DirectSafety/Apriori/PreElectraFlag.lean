module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Bound

/-!
# The Gloas flag before Electra

A guarded window from a state before Electra ends before the fork.

So its budgets read no churn of Electra or Gloas.

There the guard, the a priori drift and, under the guard, the gain budget do not read the flag.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety.Apriori

open Base

variable {preset : Preset} {config : Config}

section Raw

variable {stake slashed penalised count score slack carry pending scheduled departures partials
  budget inactive funded queued exitEnd consolidationEnd horizon forkEpochs : Nat}

/-- Before the fork the activations of the window do not read the flag. -/
private theorem windowActivationsWith_pre (gloas : Bool) (fork : 0 < forkEpochs) :
    windowActivationsWith preset config gloas count scheduled pending carry horizon forkEpochs =
      windowActivationsWith preset config false count scheduled pending carry horizon
        forkEpochs := by
  simp only [windowActivationsWith, ite_eq_left fork]

/-- Before the fork the whistleblower allowance does not read the flag. -/
private theorem whistleblowerAllowanceWith_pre (gloas : Bool) (fork : 0 < forkEpochs) :
    whistleblowerAllowanceWith preset config gloas count scheduled pending carry inactive horizon
        forkEpochs =
      whistleblowerAllowanceWith preset config false count scheduled pending carry inactive
        horizon forkEpochs := by
  simp only [whistleblowerAllowanceWith, windowActivationsWith_pre gloas fork]

/-- Up to the fork the ceiling is the active-count path, which does not read the flag. -/
private theorem stakeCeilingWith_pre (gloas : Bool) (fork : 0 < forkEpochs) {t : Nat}
    (within : t ≤ forkEpochs) :
    stakeCeilingWith preset config gloas count scheduled pending carry inactive funded horizon
        forkEpochs t =
      stakeCeilingWith preset config false count scheduled pending carry inactive funded horizon
        forkEpochs t := by
  cases t with
  | zero => simp only [stakeCeilingWith, ite_eq_left fork]
  | succ t => simp only [stakeCeilingWith, ite_eq_left (And.intro fork within)]

/-- Before the fork the departure budget does not read the flag. -/
private theorem departureBudgetWith_pre (gloas : Bool) (fork : 0 < forkEpochs) :
    departureBudgetWith preset config gloas count scheduled pending carry inactive funded queued
        exitEnd consolidationEnd horizon forkEpochs =
      departureBudgetWith preset config false count scheduled pending carry inactive funded
        queued exitEnd consolidationEnd horizon forkEpochs := by
  simp only [departureBudgetWith, ite_eq_left fork]

/-- The floor path reads its weights only before the epoch it computes. -/
private theorem stakeFloorPath_congr {weight weight' outflow : Nat → Nat} {start : Nat} :
    ∀ {t : Nat}, (∀ s < t, weight s = weight' s) →
      stakeFloorPath preset config score weight outflow start t =
        stakeFloorPath preset config score weight' outflow start t
  | 0, _ => rfl
  | t + 1, same => by
    have earlier := stakeFloorPath_congr (weight := weight) (weight' := weight')
      (outflow := outflow) (start := start) (t := t) fun s below => same s (Nat.lt_succ_of_lt below)
    simp only [stakeFloorPath, earlier, same t (Nat.lt_succ_self t)]

/-- Through the window, before a fork after its end, the floor does not read the flag. -/
private theorem stakeFloorWith_pre (gloas : Bool) (fork : 0 < forkEpochs)
    (window : horizon + 2 ≤ forkEpochs) {t : Nat} (within : t ≤ horizon + 2) :
    stakeFloorWith preset config gloas stake slashed penalised count score slack carry pending
        scheduled departures partials budget inactive funded horizon forkEpochs t =
      stakeFloorWith preset config false stake slashed penalised count score slack carry pending
        scheduled departures partials budget inactive funded horizon forkEpochs t := by
  simp only [stakeFloorWith]
  rw [stakeCeilingWith_pre gloas fork (by omega)]
  exact stakeFloorPath_congr fun s below => by rw [stakeCeilingWith_pre gloas fork (by omega)]

/-- A guard that holds with one flag before the fork holds with any other flag. -/
private theorem aprioriGuardWith_flip {gloas gloas' : Bool} (fork : 0 < forkEpochs)
    (guard : aprioriGuardWith preset config gloas stake slashed penalised count score slack carry
      pending scheduled departures partials budget inactive funded horizon forkEpochs) :
    aprioriGuardWith preset config gloas' stake slashed penalised count score slack carry
      pending scheduled departures partials budget inactive funded horizon forkEpochs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, floors, -, crossing⟩ := guard
  -- The guard ends the window before the fork.
  have window : horizon + 2 ≤ forkEpochs := crossing.resolve_left (Nat.ne_of_gt fork)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun t below => ?_,
    fun t after before => absurd (Nat.le_trans after before) (by omega), crossing⟩
  have positive := floors t below
  rw [stakeFloorWith_pre gloas fork window (by omega)] at positive
  rwa [stakeFloorWith_pre gloas' fork window (by omega)]

end Raw

section At

variable {x : ForkedBeaconState preset} {high : Nat}

/-- Before Electra the window has epochs before the fork. -/
private theorem preElectraEpochs_pos (pre : x.fork < .pectra) :
    0 < preElectraEpochs config x high := by
  unfold preElectraEpochs
  simp only [pre, ↓reduceIte]
  split_ifs <;> omega

/-- Before Electra the guard gives a window that ends before the fork. -/
private theorem window_of_guard {gloas : Bool} (pre : x.fork < .pectra)
    (guard : aprioriGuardAtWith config gloas x high) :
    driftHorizon x high + 2 ≤ preElectraEpochs config x high :=
  guard.2.2.2.2.2.2.2.2.2.2.2.2.2.resolve_left (Nat.ne_of_gt (preElectraEpochs_pos pre))

/-- Before Electra, the guard of a window holds with the flag set exactly when it holds unset. -/
theorem aprioriGuardAtWith_iff_false_of_pre (gloas : Bool) (pre : x.fork < .pectra) :
    aprioriGuardAtWith config gloas x high ↔ aprioriGuardAtWith config false x high := by
  have fork := preElectraEpochs_pos (config := config) (high := high) pre
  unfold aprioriGuardAtWith
  rw [departureBudgetWith_pre gloas fork]
  exact ⟨aprioriGuardWith_flip fork, aprioriGuardWith_flip fork⟩

/-- Before Electra the ceiling up to the fork does not read the flag. -/
private theorem stakeCeilingAtWith_pre (gloas : Bool) (pre : x.fork < .pectra) {t : Nat}
    (within : t ≤ preElectraEpochs config x high) :
    stakeCeilingAtWith config gloas x high t = stakeCeilingAtWith config false x high t :=
  stakeCeilingWith_pre gloas (preElectraEpochs_pos pre) within

/-- Before Electra the floor through a window that ends before the fork does not read the flag. -/
private theorem stakeFloorAtWith_pre (gloas : Bool) (pre : x.fork < .pectra)
    (window : driftHorizon x high + 2 ≤ preElectraEpochs config x high) {t : Nat}
    (within : t ≤ driftHorizon x high + 2) :
    stakeFloorAtWith config gloas x high t = stakeFloorAtWith config false x high t := by
  unfold stakeFloorAtWith
  rw [departureBudgetWith_pre gloas (preElectraEpochs_pos pre)]
  exact stakeFloorWith_pre gloas (preElectraEpochs_pos pre) window within

/-- Before the fork the exits of an epoch do not read the flag. -/
private theorem exitFlowAtWith_pre (gloas : Bool) {t : Nat}
    (before : t < preElectraEpochs config x high) :
    exitFlowAtWith (config := config) gloas x high t =
      exitFlowAtWith (config := config) false x high t := by
  simp only [exitFlowAtWith, exitFlowWith, ite_eq_left before]

/-- Before the fork the consolidations of an epoch do not read the flag. -/
private theorem consolidationFlowAtWith_pre (gloas : Bool) {t : Nat}
    (before : t < preElectraEpochs config x high) :
    consolidationFlowAtWith (config := config) gloas x high t =
      consolidationFlowAtWith (config := config) false x high t := by
  simp only [consolidationFlowAtWith, consolidationFlowWith, ite_eq_left before]

variable (gloas : Bool) (pre : x.fork < .pectra)
  (window : driftHorizon x high + 2 ≤ preElectraEpochs config x high)
include pre window

private theorem windowPenaltiesWith_pre :
    windowPenaltiesWith (config := config) gloas x high (driftHorizon x high + 1) =
      windowPenaltiesWith (config := config) false x high (driftHorizon x high + 1) := by
  unfold windowPenaltiesWith
  congr 1
  refine List.map_congr_left fun t member => ?_
  have below := List.mem_range.mp member
  rw [stakeCeilingAtWith_pre gloas pre (by omega), stakeFloorAtWith_pre gloas pre window (by omega)]

omit pre in
private theorem withdrawalBudgetWith_pre :
    withdrawalBudgetWith (config := config) gloas x high =
      withdrawalBudgetWith (config := config) false x high := by
  unfold withdrawalBudgetWith
  congr 1
  split_ifs
  · congr 1
    refine Finset.sum_congr rfl fun n member => ?_
    have bounds := Finset.mem_Ico.mp member
    have ends : horizonEnd x high = (getCurrentEpoch x.state).toNat + driftHorizon x high + 1 := rfl
    exact exitFlowAtWith_pre gloas (by omega)
  · rfl

private theorem roundingBudgetWith_pre :
    roundingBudgetWith (config := config) gloas x high =
      roundingBudgetWith (config := config) false x high := by
  simp only [roundingBudgetWith, windowPenaltiesWith_pre gloas pre window,
    withdrawalBudgetWith_pre gloas window,
    stakeCeilingAtWith_pre (config := config) (high := high) gloas pre
      (t := driftHorizon x high + 1) (by omega)]

omit pre in
private theorem exitFlowSum_pre :
    ((List.range (driftHorizon x high + 1)).map
        (exitFlowAtWith (config := config) gloas x high)).sum =
      ((List.range (driftHorizon x high + 1)).map
        (exitFlowAtWith (config := config) false x high)).sum := by
  congr 1
  exact List.map_congr_left fun t member =>
    exitFlowAtWith_pre gloas (by have := List.mem_range.mp member; omega)

private theorem gainBudgetWith_pre :
    gainBudgetWith (config := config) gloas x high =
      gainBudgetWith (config := config) false x high := by
  have fork := preElectraEpochs_pos (config := config) (high := high) pre
  have issuance : windowIssuanceWith (config := config) gloas x high =
      windowIssuanceWith (config := config) false x high := by
    unfold windowIssuanceWith
    congr 1
    refine List.map_congr_left fun t member => ?_
    have below := List.mem_range.mp (List.mem_filter.mp member).1
    rw [stakeCeilingAtWith_pre gloas pre (by omega)]
  have transfers : consolidationTransfersWith (config := config) gloas x high =
      consolidationTransfersWith (config := config) false x high := by
    unfold consolidationTransfersWith
    congr 1
    refine List.map_congr_left fun t member => ?_
    have below := List.mem_range.mp (List.mem_filter.mp member).1
    exact consolidationFlowAtWith_pre gloas (by omega)
  have allowance : whistleblowerAllowanceAtWith (config := config) gloas x high =
      whistleblowerAllowanceAtWith (config := config) false x high := by
    simp only [whistleblowerAllowanceAtWith, ite_eq_left fork,
      whistleblowerAllowanceWith_pre gloas fork]
  simp only [gainBudgetWith, activationBudgetWith, creditBudgetWith, exitFlowSum_pre gloas window,
    issuance, transfers, allowance, roundingBudgetWith_pre gloas pre window]

omit pre in
private theorem windowEdgeLoadWith_pre :
    windowEdgeLoadWith (config := config) gloas x high =
      windowEdgeLoadWith (config := config) false x high := by
  simp only [windowEdgeLoadWith, exitFlowAtWith_pre (config := config) (x := x) (high := high) gloas
      (t := driftHorizon x high) (by omega),
    exitFlowAtWith_pre (config := config) (x := x) (high := high) gloas
      (t := driftHorizon x high + 1) (by omega),
    consolidationFlowAtWith_pre (config := config) (x := x) (high := high) gloas
      (t := driftHorizon x high) (by omega),
    consolidationFlowAtWith_pre (config := config) (x := x) (high := high) gloas
      (t := driftHorizon x high + 1) (by omega)]

omit window in
/-- Before Electra the a priori drift of a window does not read the flag. -/
theorem driftWith_eq_false_of_pre :
    driftWith (config := config) gloas x high = driftWith (config := config) false x high := by
  unfold driftWith
  by_cases guard : aprioriGuardAtWith config false x high
  · have window := window_of_guard pre guard
    have departures : departureBudgetAtWith (config := config) gloas x high =
        departureBudgetAtWith (config := config) false x high :=
      departureBudgetWith_pre gloas (preElectraEpochs_pos pre)
    rw [ite_eq_left ((aprioriGuardAtWith_iff_false_of_pre gloas pre).mpr guard), ite_eq_left guard,
      departures, windowPenaltiesWith_pre gloas pre window, roundingBudgetWith_pre gloas pre window,
      gainBudgetWith_pre gloas pre window, windowEdgeLoadWith_pre gloas window]
  · rw [ite_eq_right (mt (aprioriGuardAtWith_iff_false_of_pre gloas pre).mp guard),
      ite_eq_right guard]

omit window in
/-- Before Electra, under the guard, the gain budget does not read the flag. -/
theorem gainBudgetWith_eq_false_of_pre (guard : aprioriGuardAtWith config gloas x high) :
    gainBudgetWith (config := config) gloas x high =
      gainBudgetWith (config := config) false x high :=
  gainBudgetWith_pre gloas pre (window_of_guard pre guard)

omit window in
/-- Before Electra, under the guard, the penalties of the window do not read the flag. -/
theorem windowPenaltiesWith_eq_false_of_pre (guard : aprioriGuardAtWith config gloas x high) :
    windowPenaltiesWith (config := config) gloas x high (driftHorizon x high + 1) =
      windowPenaltiesWith (config := config) false x high (driftHorizon x high + 1) :=
  windowPenaltiesWith_pre gloas pre (window_of_guard pre guard)

omit window in
/-- Before Electra, under the guard, the withdrawal budget does not read the flag. -/
theorem withdrawalBudgetWith_eq_false_of_pre (guard : aprioriGuardAtWith config gloas x high) :
    withdrawalBudgetWith (config := config) gloas x high =
      withdrawalBudgetWith (config := config) false x high :=
  withdrawalBudgetWith_pre gloas (window_of_guard pre guard)

end At

end EthLib.Consensus.DirectSafety.Apriori
