module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Bound

/-!
# An envelope of the a priori drift at the PQ entry state

At the PQ entry state the window has no epoch before Electra, and it takes the churns of Gloas.

So the drift there is at most a formula that is monotone in each number of a record.

The record bounds each observable: a floor for the unslashed active stake, and ceilings.

The envelope is the formula of the drift on that record, made looser where the formula branches.

It drops the queue starts, the conditions on them, and one term of each least value.

It reads the unslashed floor in place of the active stake, with no slashed stake.

The guard of the record is the guard of the formula on its numbers.

When the guard of the record holds, the guard at the state holds, and the drift is within it.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config}

/-- Numbers that bound the observables of a state that the a priori drift reads.

Each field is a ceiling of one observable, except the first, a floor. -/
structure PqEntryCeilings where
  /-- A floor of the active stake less the slashed active stake. -/
  unslashed : Nat
  /-- A ceiling of the number of active keys. -/
  count : Nat
  /-- A ceiling of the number of validators with an activation epoch set and to come. -/
  scheduled : Nat
  /-- A ceiling of the stake that has no activation epoch yet. -/
  pending : Nat
  /-- A ceiling of the deposit balance to consume. -/
  carry : Nat
  /-- A ceiling of the number of exited validators that can still be slashed. -/
  inactive : Nat
  /-- A ceiling of the funded stake plus the stake active only at the previous epoch. -/
  funded : Nat
  /-- A ceiling of the inactivity score that the penalties start from. -/
  score : Nat
  /-- A ceiling of the slack of the effective balances above the balances. -/
  slack : Nat
  /-- A ceiling of the stake of slashed, inactive validators not yet withdrawable. -/
  penalised : Nat
  /-- A ceiling of the stake that exits within the window. -/
  exits : Nat
  /-- A ceiling of the pending partial withdrawals due within the window. -/
  partials : Nat
  /-- A ceiling of the carry of both queues that the departure budget reads. -/
  queued : Nat
  /-- A ceiling of the exit balance to consume. -/
  exitCarry : Nat
  /-- A ceiling of the consolidation balance to consume. -/
  consolidationCarry : Nat
  /-- A ceiling of the stake of validators neither active nor exited. -/
  preActive : Nat
  /-- A ceiling of the capped excess of the balances of the active keys. -/
  cappedExcess : Nat
  /-- A ceiling of the consolidation credits due within the window. -/
  credits : Nat
  /-- A ceiling of the excess of the pending consolidation sources that count. -/
  sourceExcess : Nat
  /-- A ceiling of the largest stake that exits in two adjacent epochs of the window. -/
  adjacent : Nat
  /-- A ceiling of the stake active only at the previous epoch. -/
  previousOnly : Nat
  /-- A ceiling of the largest growth room of the keys that exit in one epoch of the window. -/
  cohort : Nat
  /-- A ceiling of the slashable base: the unslashed stake not yet withdrawable. -/
  base : Nat

namespace PqEntryCeilings

variable (R : PqEntryCeilings)

/-- The departure budget of the record, with both queues open from the start of the window. -/
def budget (horizon : Nat) : Nat :=
  departureBudgetWith preset config true R.count R.scheduled R.pending R.carry R.inactive R.funded
    R.queued 0 0 horizon 0

/-- The ceiling of the record at each epoch of the window. -/
def ceiling (horizon : Nat) : Nat → Nat :=
  stakeCeilingWith preset config true R.count R.scheduled R.pending R.carry R.inactive R.funded
    horizon 0

/-- The floor of the record at each epoch of the window.

It starts from the floor of the unslashed active stake, with no slashed stake left to remove. -/
def floor (horizon : Nat) : Nat → Nat :=
  stakeFloorWith preset config true R.unslashed 0 R.penalised R.count R.score R.slack R.carry
    R.pending R.scheduled R.exits R.partials
    (R.budget (preset := preset) (config := config) horizon)
    R.inactive R.funded horizon 0

/-- The guard of the record: the guard of the formula on its numbers. -/
def Guard (horizon : Nat) : Prop :=
  aprioriGuardWith preset config true R.unslashed 0 R.penalised R.count R.score R.slack R.carry
    R.pending R.scheduled R.exits R.partials
    (R.budget (preset := preset) (config := config) horizon)
    R.inactive R.funded horizon 0

/-- The exits of each epoch of the window, at the ceiling of the record. -/
def exitFlow (horizon : Nat) : Nat → Nat :=
  exitFlowWith preset config true R.count R.scheduled horizon 0
    (R.ceiling (preset := preset) (config := config) horizon)

/-- The consolidations of each epoch of the window, at the ceiling of the record. -/
def consolidationFlow (horizon : Nat) : Nat → Nat :=
  consolidationFlowWith preset config true horizon 0
    (R.ceiling (preset := preset) (config := config) horizon)

/-- The non-slashing penalties of the window, at the ceiling and the floor of the record. -/
def penalties (horizon : Nat) : Nat :=
  ((List.range (horizon + 1)).map fun t =>
    epochPenalty preset config R.score
      (R.ceiling (preset := preset) (config := config) horizon t + R.penalised)
      (R.floor (preset := preset) (config := config) horizon t) t).sum

/-- The stake paid out in the window, with the exit queue open from its start.

The capacity ends a withdrawal delay before the end of the window. -/
def withdrawals (horizon : Nat) : Nat :=
  R.partials + R.exitCarry +
    ((List.range (horizon + 2 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)).map
      (R.exitFlow (preset := preset) (config := config) horizon)).sum

/-- The rounding of downward hysteresis over the window, without the bound of the sweeps. -/
def rounding (horizon : Nat) : Nat :=
  let losses := R.slack + R.penalties (preset := preset) (config := config) horizon
  preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
    min (finalKeyCount preset R.unslashed R.count
        (R.ceiling (preset := preset) (config := config) horizon (horizon + 1)))
      (min ((losses + R.withdrawals (preset := preset) (config := config) horizon) /
          preset.downwardBand)
        (losses / preset.downwardBand + R.count))

/-- The whistleblower allowance of the window.

It is at most the allowance `Omega` of the counts.

When `WQ` is at least 2 it is also at most the base and the flows of the window over `WQ - 1`. -/
def whistleblower (horizon : Nat) : Nat :=
  let omega := whistleblowerAllowanceWith preset config true R.count R.scheduled R.pending R.carry
    R.inactive horizon 0
  if 2 ≤ preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat then
    min omega ((R.base +
        ((List.range (horizon + 1)).map fun t =>
          2 * preset.epochIssuanceBeforeAltair (R.ceiling (preset := preset) (config := config)
            horizon t)).sum +
        R.carry +
        ((List.range (horizon + 1)).map (R.exitFlow (preset := preset) (config := config)
          horizon)).sum) /
      (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1))
  else omega

/-- The credits of the window, with the whistleblower allowance and all transfers. -/
def creditBudget (horizon : Nat) : Nat :=
  R.cappedExcess + R.credits + R.whistleblower (preset := preset) (config := config) horizon +
      ((List.range (horizon + 1)).map fun t =>
        2 * preset.epochIssuanceBeforeAltair (R.ceiling (preset := preset) (config := config)
          horizon t)).sum +
    ((List.range (horizon + 2 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)).map
      (R.consolidationFlow (preset := preset) (config := config) horizon)).sum

/-- The gain budget of the window: activations, credits, source excess, rounding and carry. -/
def gain (horizon : Nat) : Nat :=
  (R.preActive + R.carry +
      ((List.range (horizon + 1)).map (R.exitFlow (preset := preset) (config := config)
        horizon)).sum) +
    R.creditBudget (preset := preset) (config := config) horizon + R.sourceExcess +
    (R.rounding (preset := preset) (config := config) horizon + R.consolidationCarry)

/-- Twice the larger load of the last two epochs of the window, plus one largest balance. -/
def edgeLoad (horizon : Nat) : Nat :=
  2 * max (R.exitFlow (preset := preset) (config := config) horizon horizon +
        R.consolidationFlow (preset := preset) (config := config) horizon horizon)
    (R.exitFlow (preset := preset) (config := config) horizon (horizon + 1) +
      R.consolidationFlow (preset := preset) (config := config) horizon (horizon + 1)) +
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat

/-- The envelope: the formula of the drift on the record, made looser where it branches.

It reads the unslashed floor in place of the active stake. -/
def envelope (horizon : Nat) : Nat :=
  2 * (R.budget (preset := preset) (config := config) horizon + R.partials + R.exits + R.slack +
      R.penalties (preset := preset) (config := config) horizon +
      R.rounding (preset := preset) (config := config) horizon) +
    R.gain (preset := preset) (config := config) horizon +
    2 * R.adjacent + R.previousOnly + 2 * R.cohort +
    2 * max (R.edgeLoad (preset := preset) (config := config) horizon)
      (R.gain (preset := preset) (config := config) horizon)

/-- A state of a window through `high + 1` whose observables the record bounds. -/
structure Bounds (x : ForkedBeaconState preset) (high : Nat) : Prop where
  unslashed : R.unslashed ≤ referenceStake x - slashedActiveStake x
  count : referenceCount x ≤ R.count
  scheduled : scheduledActivationCount x ≤ R.scheduled
  pending : unassignedPreStake x ≤ R.pending
  carry : fundingCarry x ≤ R.carry
  inactive : exitedSlashableCount x ≤ R.inactive
  funded : fundedStake x + previousOnlyStake x ≤ R.funded
  score : startInactivityScore config x ≤ R.score
  slack : startSlack x ≤ R.slack
  penalised : slashedUnwithdrawnStake x ≤ R.penalised
  exits : scheduledExitStake x (driftHorizon x high) ≤ R.exits
  partials : duePartialWithdrawals x (driftHorizon x high) ≤ R.partials
  queued : queueCarry x high ≤ R.queued
  exitCarry : exitBalanceCarry x ≤ R.exitCarry
  consolidationCarry : consolidationBalanceCarry x ≤ R.consolidationCarry
  preActive : preActiveStake x ≤ R.preActive
  cappedExcess : initialCappedExcess x ≤ R.cappedExcess
  credits : dueConsolidationCredits x (driftHorizon x high) ≤ R.credits
  sourceExcess : pendingSourceExcess x high ≤ R.sourceExcess
  adjacent : adjacentExitStake x (driftHorizon x high) ≤ R.adjacent
  previousOnly : previousOnlyStake x ≤ R.previousOnly
  cohort : exitCohortGrowth x high ≤ R.cohort
  base : slashableBase x ≤ R.base

end PqEntryCeilings

/-! ## The formula over its inputs, at a window from Electra -/

namespace PqEntryEnvelope

/-- A filtered sum over a range is at most the full sum of a larger summand. -/
private theorem sum_filter_le (p : Nat → Bool) (g g' : Nat → Nat) (n : Nat)
    (each : ∀ t < n, g t ≤ g' t) :
    (((List.range n).filter p).map g).sum ≤ ((List.range n).map g').sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.map_append, List.sum_append,
      List.sum_append]
    refine Nat.add_le_add (ih fun t lt => each t (by omega)) ?_
    have last := each n (by omega)
    by_cases hp : p n = true
    · simp [List.filter, hp, last]
    · simp [List.filter, hp]

/-- A sum over a list range is the sum over the matching finite range. -/
private theorem list_sum_range (g : Nat → Nat) (n : Nat) :
    ((List.range n).map g).sum = ∑ m ∈ Finset.range n, g m := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- The whistleblower allowance from Electra grows with the counts and the funding. -/
private theorem whistleblower_le {g : Bool} {c c' s s' p p' ca ca' i i' H : Nat}
    (hc : c ≤ c') (hs : s ≤ s') (hp : p ≤ p') (hca : ca ≤ ca') (hi : i ≤ i') :
    whistleblowerAllowanceWith preset config g c s p ca i H 0 ≤
      whistleblowerAllowanceWith preset config g c' s' p' ca' i' H 0 := by
  simp only [whistleblowerAllowanceWith, windowActivationsWith, Nat.lt_irrefl, ↓reduceIte]
  refine Nat.div_le_div_right (Nat.mul_le_mul_right _ ?_)
  have funding := Nat.div_le_div_right (c := preset.MAX_EFFECTIVE_BALANCE.toNat)
    (show p + ca + depositCapFor config g * (H + 2) ≤ p' + ca' + depositCapFor config g * (H + 2)
      by omega)
  omega

/-- The ceiling from Electra grows with each of its inputs. -/
private theorem ceiling_le {g : Bool} {c c' s s' p p' ca ca' i i' f f' H : Nat}
    (hc : c ≤ c') (hs : s ≤ s') (hp : p ≤ p') (hca : ca ≤ ca') (hi : i ≤ i') (hf : f ≤ f')
    (t : Nat) :
    stakeCeilingWith preset config g c s p ca i f H 0 t ≤
      stakeCeilingWith preset config g c' s' p' ca' i' f' H 0 t := by
  induction t with
  | zero =>
    simp only [stakeCeilingWith, Nat.lt_irrefl, ↓reduceIte]
    have := whistleblower_le (preset := preset) (config := config) (g := g) (H := H)
      hc hs hp hca hi
    omega
  | succ t ih =>
    simp only [stakeCeilingWith, Nat.lt_irrefl, false_and, ↓reduceIte]
    have issuance := preset.epochIssuanceBeforeAltair_mono ih
    omega

/-- The departure budget from Electra grows with its inputs and is largest with open queues. -/
private theorem departureBudget_le {g : Bool} {c c' s s' p p' ca ca' i i' f f' q q' xe ce H : Nat}
    (hc : c ≤ c') (hs : s ≤ s') (hp : p ≤ p') (hca : ca ≤ ca') (hi : i ≤ i') (hf : f ≤ f')
    (hq : q ≤ q') :
    departureBudgetWith preset config g c s p ca i f q xe ce H 0 ≤
      departureBudgetWith preset config g c' s' p' ca' i' f' q' 0 0 H 0 := by
  have last := ceiling_le (preset := preset) (config := config) (g := g) (H := H)
    hc hs hp hca hi hf (H + 1)
  simp only [departureBudgetWith, Nat.lt_irrefl, ↓reduceIte]
  have exits := Nat.mul_le_mul (show H + 2 - xe ≤ H + 2 - 0 by omega)
    (exitCapFor_mono (preset := preset) (config := config) g last)
  have consolidations := Nat.mul_le_mul (show H + 2 - ce ≤ H + 2 - 0 by omega)
    (consolidationChurnFor_mono (preset := preset) (config := config) g last)
  omega

/-- The keys at the end of the window fall with the stake and grow with the count and ceiling. -/
private theorem finalKeyCount_le {stake stake' count count' last last' : Nat}
    (hstake : stake' ≤ stake) (hcount : count ≤ count') (hlast : last ≤ last') :
    finalKeyCount preset stake count last ≤ finalKeyCount preset stake' count' last' :=
  Nat.add_le_add hcount (Nat.div_le_div_right (by omega))

/-- The non-slashing penalty grows with the score and weight and falls with a positive floor. -/
private theorem epochPenalty_le {sc sc' w w' l l' t : Nat} (score : sc ≤ sc') (weight : w ≤ w')
    (lower : l' ≤ l) (pos : 0 < l') :
    epochPenalty preset config sc w l t ≤ epochPenalty preset config sc' w' l' t := by
  unfold epochPenalty
  have root : 0 < l'.sqrt := Nat.sqrt_pos.mpr pos
  refine Nat.add_le_add (Nat.div_le_div (Nat.mul_le_mul_left _ weight)
    (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt lower)) (Nat.mul_ne_zero (by decide) root.ne')) ?_
  exact Nat.div_le_div_right (Nat.mul_le_mul weight (by omega))

/-- The floor path falls when its start falls and its score and weights grow. -/
private theorem floorPath_le {sc sc' : Nat} {w w' o : Nat → Nat} {s s' : Nat} (score : sc ≤ sc')
    (start : s' ≤ s) (weight : ∀ k, w k ≤ w' k) (t : Nat) :
    stakeFloorPath preset config sc' w' o s' t ≤ stakeFloorPath preset config sc w o s t := by
  induction t with
  | zero => exact start
  | succ t ih =>
    simp only [stakeFloorPath]
    generalize stakeFloorPath preset config sc' w' o s' t = a' at ih ⊢
    generalize stakeFloorPath preset config sc w o s t = a at ih ⊢
    -- A floor at zero stays at zero; otherwise the penalty of the record is larger.
    rcases Nat.eq_zero_or_pos a' with zero | pos
    · subst zero
      simp
    · have penalty := epochPenalty_le (preset := preset) (config := config) (t := t) score
        (weight t) ih pos
      omega

/-- A start that loses more from a smaller stake is smaller. -/
private theorem start_le {u W Z sl sl' k k' q q' pa pa' d d' b b' : Nat} (hu : u ≤ W - Z)
    (hsl : sl ≤ sl') (hk : k ≤ k') (hq : q ≤ q') (hpa : pa ≤ pa') (hd : d ≤ d') (hb : b ≤ b') :
    u - 0 - sl' - k' - q' - pa' - d' - b' ≤ W - Z - sl - k - q - pa - d - b := by
  omega

/-- The floor of the record is at most the floor from Electra at the inputs that it bounds. -/
private theorem floor_le {g : Bool}
    {W Z Y c sc sl ca p s d pa b i f u Y' c' sc' sl' ca' p' s' d' pa' b' i' f' H : Nat}
    (hu : u ≤ W - Z) (hY : Y ≤ Y') (hc : c ≤ c') (hsc : sc ≤ sc') (hsl : sl ≤ sl')
    (hca : ca ≤ ca') (hp : p ≤ p') (hs : s ≤ s') (hd : d ≤ d') (hpa : pa ≤ pa') (hb : b ≤ b')
    (hi : i ≤ i') (hf : f ≤ f') (t : Nat) :
    stakeFloorWith preset config g u 0 Y' c' sc' sl' ca' p' s' d' pa' b' i' f' H 0 t ≤
      stakeFloorWith preset config g W Z Y c sc sl ca p s d pa b i f H 0 t := by
  have last := ceiling_le (preset := preset) (config := config) (g := g) (H := H)
    hc hs hp hca hi hf (H + 1)
  unfold stakeFloorWith
  refine floorPath_le hsc ?_ (fun k => Nat.add_le_add
    (ceiling_le (preset := preset) (config := config) hc hs hp hca hi hf k) hY) t
  -- The start of the record loses at least as much from a smaller stake.
  have keys := Nat.mul_le_mul_left preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    (finalKeyCount_le (preset := preset) (show u ≤ W by omega) hc last)
  have penalties := Nat.div_le_div_right (c := minSlashingPenaltyQuotient preset 0) last
  unfold stakeFloorStart
  exact start_le hu hsl keys penalties hpa hd hb

/-- The guard from Electra at numbers that the record bounds follows from the record's guard. -/
private theorem guard_le {g : Bool}
    {W Z Y c sc sl ca p s d pa b i f u Y' c' sc' sl' ca' p' s' d' pa' b' i' f' H : Nat}
    (hu : u ≤ W - Z) (hY : Y ≤ Y') (hc : c ≤ c') (hsc : sc ≤ sc') (hsl : sl ≤ sl')
    (hca : ca ≤ ca') (hp : p ≤ p') (hs : s ≤ s') (hd : d ≤ d') (hpa : pa ≤ pa') (hb : b ≤ b')
    (hi : i ≤ i') (hf : f ≤ f')
    (guard : aprioriGuardWith preset config g u 0 Y' c' sc' sl' ca' p' s' d' pa' b' i' f' H 0) :
    aprioriGuardWith preset config g W Z Y c sc sl ca p s d pa b i f H 0 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, short, floor, ratio, cross⟩ := guard
  have floors := fun t => floor_le (preset := preset) (config := config) (g := g) (H := H)
    hu hY hc hsc hsl hca hp hs hd hpa hb hi hf t
  refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, short,
    fun t lt => Nat.lt_of_lt_of_le (floor t lt) (floors t), fun t start inside => ?_, cross⟩
  -- The ceiling is lower and the floor higher.
  have := ceiling_le (preset := preset) (config := config) (g := g) (H := H)
    hc hs hp hca hi hf t
  have := ratio t start inside
  have := floors t
  omega

end PqEntryEnvelope

namespace PqEntryEnvelope

section State

variable {x : ForkedBeaconState preset} {high : Nat} (R : PqEntryCeilings)
  (bounds : R.Bounds (config := config) x high)

include bounds

/-- The departure budget at the state, from Electra, is at most the record's. -/
private theorem departureAt_le :
    departureBudgetWith preset config true (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (exitedSlashableCount x)
        (fundedStake x + previousOnlyStake x) (queueCarry x high)
        (exitQueueStart x - (getCurrentEpoch x.state).toNat)
        (consolidationQueueStart x - (getCurrentEpoch x.state).toNat) (driftHorizon x high) 0 ≤
      R.budget (preset := preset) (config := config) (driftHorizon x high) :=
  departureBudget_le bounds.count bounds.scheduled bounds.pending bounds.carry bounds.inactive
    bounds.funded bounds.queued

variable (noPre : preElectraEpochs config x high = 0)

include noPre

/-- The ceiling at the state is at most the record's at each epoch. -/
private theorem ceilingAt_le (t : Nat) :
    stakeCeilingAtWith config true x high t ≤
      R.ceiling (preset := preset) (config := config) (driftHorizon x high) t := by
  unfold stakeCeilingAtWith
  rw [noPre]
  exact ceiling_le bounds.count bounds.scheduled bounds.pending bounds.carry bounds.inactive
    bounds.funded t

/-- The floor of the record is at most the floor at the state at each epoch. -/
private theorem floorAt_le (t : Nat) :
    R.floor (preset := preset) (config := config) (driftHorizon x high) t ≤
      stakeFloorAtWith config true x high t := by
  unfold stakeFloorAtWith
  rw [noPre]
  exact floor_le bounds.unslashed bounds.penalised bounds.count bounds.score bounds.slack
    bounds.carry bounds.pending bounds.scheduled bounds.exits bounds.partials
    (departureAt_le R bounds) bounds.inactive bounds.funded t

/-- The exits of an epoch at the state are at most the record's. -/
private theorem flowAt_le (t : Nat) :
    exitFlowAtWith (config := config) true x high t ≤
      R.exitFlow (preset := preset) (config := config) (driftHorizon x high) t := by
  have ceiling := ceilingAt_le R bounds noPre t
  simp only [exitFlowAtWith, PqEntryCeilings.exitFlow, exitFlowWith, noPre, Nat.not_lt_zero,
    ↓reduceIte]
  exact exitChurnFor_mono true ceiling

/-- The consolidations of an epoch at the state are at most the record's. -/
private theorem consolidationFlowAt_le (t : Nat) :
    consolidationFlowAtWith (config := config) true x high t ≤
      R.consolidationFlow (preset := preset) (config := config) (driftHorizon x high) t := by
  have ceiling := ceilingAt_le R bounds noPre (driftHorizon x high + 1)
  simp only [consolidationFlowAtWith, PqEntryCeilings.consolidationFlow, consolidationFlowWith,
    noPre, Nat.not_lt_zero, ↓reduceIte]
  exact consolidationChurnFor_mono true ceiling

/-- The penalties at the state are at most the record's, where the record's floors are positive. -/
private theorem penaltiesAt_le
    (pos : ∀ t < driftHorizon x high + 2,
      0 < R.floor (preset := preset) (config := config) (driftHorizon x high) t) :
    windowPenaltiesWith (config := config) true x high (driftHorizon x high + 1) ≤
      R.penalties (preset := preset) (config := config) (driftHorizon x high) := by
  unfold windowPenaltiesWith PqEntryCeilings.penalties
  refine List.sum_le_sum fun t member => ?_
  have lt := List.mem_range.mp member
  exact epochPenalty_le bounds.score
    (Nat.add_le_add (ceilingAt_le R bounds noPre t) bounds.penalised)
    (floorAt_le R bounds noPre t) (pos t (by omega))

/-- The exit capacity at the state, after its queue start, is at most the record's. -/
private theorem exitCapacityAt_le :
    ∑ n ∈ Finset.Ico (max ((getCurrentEpoch x.state).toNat + preElectraEpochs config x high)
        (exitQueueStart x + 1))
        (horizonEnd x high - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat + 1),
      exitFlowAtWith (config := config) true x high (n - (getCurrentEpoch x.state).toNat) ≤
    ((List.range (driftHorizon x high + 2 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)).map
      (R.exitFlow (preset := preset) (config := config) (driftHorizon x high))).sum := by
  rw [list_sum_range, noPre]
  unfold horizonEnd
  generalize (getCurrentEpoch x.state).toNat = e
  generalize config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = dl
  -- Each epoch of the capacity is in the window, at an offset before its end less the delay.
  calc _ ≤ ∑ n ∈ Finset.Ico e (e + (driftHorizon x high + 2 - dl)),
          exitFlowAtWith (config := config) true x high (n - e) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun n member => by simp only [Finset.mem_Ico] at member ⊢; omega)
          fun _ _ _ => Nat.zero_le _
    _ = ∑ m ∈ Finset.range (driftHorizon x high + 2 - dl),
          exitFlowAtWith (config := config) true x high m := by
        exact Finset.sum_nbij' (fun n => n - e) (fun m => e + m) (by intro n; simp; omega)
          (by intro n; simp) (by intro n; simp; omega) (by intro n; simp) (by intro n _; rfl)
    _ ≤ _ := Finset.sum_le_sum fun m _ => flowAt_le R bounds noPre m

/-- The stake paid out at the state is at most the record's. -/
private theorem withdrawalsAt_le :
    withdrawalBudgetWith (config := config) true x high ≤
      R.withdrawals (preset := preset) (config := config) (driftHorizon x high) := by
  have capacity := exitCapacityAt_le R bounds noPre
  have partials := bounds.partials
  have carry := bounds.exitCarry
  unfold withdrawalBudgetWith PqEntryCeilings.withdrawals
  split_ifs <;> omega

/-- The rounding at the state is at most the record's. -/
private theorem roundingAt_le
    (pos : ∀ t < driftHorizon x high + 2,
      0 < R.floor (preset := preset) (config := config) (driftHorizon x high) t) :
    roundingBudgetWith (config := config) true x high ≤
      R.rounding (preset := preset) (config := config) (driftHorizon x high) := by
  have losses := Nat.add_le_add bounds.slack (penaltiesAt_le R bounds noPre pos)
  have withdrawals := withdrawalsAt_le R bounds noPre
  have stake := bounds.unslashed
  have count := bounds.count
  have keys := finalKeyCount_le (preset := preset) (show R.unslashed ≤ referenceStake x by omega)
    count (ceilingAt_le R bounds noPre (driftHorizon x high + 1))
  have scaled := Nat.div_le_div_right (c := preset.downwardBand) losses
  unfold roundingBudgetWith PqEntryCeilings.rounding
  dsimp only
  exact Nat.mul_le_mul_left _ (min_le_min keys (min_le_min (Nat.div_le_div_right (by omega))
    ((min_le_left _ _).trans (by omega))))

/-- The credits at the state are at most the record's. -/
private theorem creditAt_le :
    creditBudgetWith (config := config) true x high ≤
      R.creditBudget (preset := preset) (config := config) (driftHorizon x high) := by
  have issuance : windowIssuanceWith (config := config) true x high ≤
      ((List.range (driftHorizon x high + 1)).map fun t =>
        2 * preset.epochIssuanceBeforeAltair (R.ceiling (preset := preset) (config := config)
          (driftHorizon x high) t)).sum := by
    unfold windowIssuanceWith
    exact sum_filter_le _ _ _ _ fun t _ => Nat.mul_le_mul_left 2
      (preset.epochIssuanceBeforeAltair_mono (ceilingAt_le R bounds noPre t))
  have allowance := whistleblower_le (preset := preset) (config := config) (g := true)
    (H := driftHorizon x high) bounds.count bounds.scheduled bounds.pending bounds.carry
    bounds.inactive
  have flows := List.sum_le_sum (l := List.range (driftHorizon x high + 1))
    fun t _ => flowAt_le R bounds noPre t
  have base := bounds.base
  have carry := bounds.carry
  -- The allowance at the state is a least value with the allowance, or the allowance.
  have whistleblower : whistleblowerAllowanceAtWith (config := config) true x high ≤
      R.whistleblower (preset := preset) (config := config) (driftHorizon x high) := by
    simp only [whistleblowerAllowanceAtWith, PqEntryCeilings.whistleblower, noPre, Nat.lt_irrefl,
      ↓reduceIte]
    split_ifs
    · exact min_le_min allowance (Nat.div_le_div_right (by omega))
    · exact allowance
  have transfers : consolidationTransfersWith (config := config) true x high ≤
      ((List.range (driftHorizon x high + 2 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)).map
        (R.consolidationFlow (preset := preset) (config := config) (driftHorizon x high))).sum := by
    unfold consolidationTransfersWith
    exact sum_filter_le _ _ _ _ fun t _ => consolidationFlowAt_le R bounds noPre t
  have excess := bounds.cappedExcess
  have credits := bounds.credits
  unfold creditBudgetWith PqEntryCeilings.creditBudget
  omega

/-- The gain budget at the state is at most the record's. -/
private theorem gainAt_le (electra : .pectra ≤ x.fork)
    (pos : ∀ t < driftHorizon x high + 2,
      0 < R.floor (preset := preset) (config := config) (driftHorizon x high) t) :
    gainBudgetWith (config := config) true x high ≤
      R.gain (preset := preset) (config := config) (driftHorizon x high) := by
  have flows := List.sum_le_sum (l := List.range (driftHorizon x high + 1))
    fun t _ => flowAt_le R bounds noPre t
  have activations : activationBudgetWith (config := config) true x high ≤
      R.preActive + R.carry + ((List.range (driftHorizon x high + 1)).map
        (R.exitFlow (preset := preset) (config := config) (driftHorizon x high))).sum := by
    have := bounds.preActive
    have := bounds.carry
    unfold activationBudgetWith
    simp only [noPre, Nat.lt_irrefl, ↓reduceIte]
    omega
  have credits := creditAt_le R bounds noPre
  have excess := bounds.sourceExcess
  have rounding := roundingAt_le R bounds noPre pos
  -- The due consolidation carry is the carry, or zero.
  have carry : dueConsolidationCarry (config := config) x high ≤ R.consolidationCarry := by
    have := bounds.consolidationCarry
    unfold dueConsolidationCarry
    generalize consolidationBalanceCarry x = cc at this ⊢
    split_ifs <;> omega
  unfold gainBudgetWith PqEntryCeilings.gain
  simp only [electra, ↓reduceIte]
  omega

/-- The edge load at the state is at most the record's. -/
private theorem edgeAt_le :
    windowEdgeLoadWith (config := config) true x high ≤
      R.edgeLoad (preset := preset) (config := config) (driftHorizon x high) := by
  unfold windowEdgeLoadWith PqEntryCeilings.edgeLoad
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (max_le_max
    (Nat.add_le_add (flowAt_le R bounds noPre _) (consolidationFlowAt_le R bounds noPre _))
    (Nat.add_le_add (flowAt_le R bounds noPre _) (consolidationFlowAt_le R bounds noPre _)))) _

end State

end PqEntryEnvelope

/-- A window from a PQ state has no epoch before Electra. -/
theorem preElectraEpochs_of_pq {x : ForkedBeaconState preset} (pq : .pq ≤ x.fork)
    (high : Nat) :
    preElectraEpochs config x high = 0 := by
  simp [preElectraEpochs, show ¬ x.fork < .pectra from fun early =>
    absurd (Nat.lt_of_le_of_lt pq early) (by decide)]

/-- A window from a PQ state reaches Gloas. -/
theorem reachesGloas_of_pq {x : ForkedBeaconState preset} (pq : .pq ≤ x.fork) (high : Nat) :
    reachesGloas config x high = true := by
  simp [reachesGloas, show Fork.glamsterdam ≤ x.fork from Nat.le_trans (by decide) pq]

open PqEntryEnvelope in
/-- The guard of the record gives the guard of the window at a PQ state that it bounds. -/
theorem forkGuardAt_of_ceilings {x : ForkedBeaconState preset} {high : Nat}
    (R : PqEntryCeilings) (bounds : R.Bounds (config := config) x high) (pq : .pq ≤ x.fork)
    (guard : R.Guard (preset := preset) (config := config) (driftHorizon x high)) :
    forkGuardAt config x high := by
  -- From PQ the window has no epoch before Electra and takes the churns of Gloas.
  have noPre := preElectraEpochs_of_pq (config := config) pq high
  have gloas := reachesGloas_of_pq (config := config) pq high
  unfold forkGuardAt aprioriGuardAtWith
  rw [gloas, noPre]
  exact guard_le bounds.unslashed bounds.penalised bounds.count bounds.score
    bounds.slack bounds.carry bounds.pending bounds.scheduled bounds.exits bounds.partials
    (departureAt_le R bounds) bounds.inactive bounds.funded guard

open PqEntryEnvelope in
/-- Under the guard of the record, the drift of the window at a PQ state it bounds is within it. -/
theorem forkDrift_le_envelope {x : ForkedBeaconState preset} {high : Nat}
    (R : PqEntryCeilings) (bounds : R.Bounds (config := config) x high) (pq : .pq ≤ x.fork)
    (guard : R.Guard (preset := preset) (config := config) (driftHorizon x high)) :
    forkDrift (config := config) x high ≤
      R.envelope (preset := preset) (config := config) (driftHorizon x high) := by
  -- From PQ the window has no epoch before Electra and takes the churns of Gloas.
  have electra : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
  have noPre := preElectraEpochs_of_pq (config := config) pq high
  have gloas := reachesGloas_of_pq (config := config) pq high
  have guardAt := forkGuardAt_of_ceilings R bounds pq guard
  unfold forkGuardAt at guardAt
  rw [gloas] at guardAt
  have clauses := guard
  unfold PqEntryCeilings.Guard at clauses
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, pos, -, -⟩ := clauses
  have departures : departureBudgetAtWith (config := config) true x high ≤
      R.budget (preset := preset) (config := config) (driftHorizon x high) := by
    unfold departureBudgetAtWith
    rw [noPre]
    exact departureAt_le R bounds
  have penalties := penaltiesAt_le R bounds noPre pos
  have rounding := roundingAt_le R bounds noPre pos
  have gains := gainAt_le R bounds noPre electra pos
  have edge := edgeAt_le R bounds noPre
  have partials := bounds.partials
  have exits := bounds.exits
  have slack := bounds.slack
  have adjacent := bounds.adjacent
  have previous := bounds.previousOnly
  have cohort := bounds.cohort
  unfold forkDrift driftWith
  rw [gloas]
  simp only [guardAt, ↓reduceIte]
  unfold PqEntryCeilings.envelope
  omega

end EthLib.Consensus.DirectSafety
