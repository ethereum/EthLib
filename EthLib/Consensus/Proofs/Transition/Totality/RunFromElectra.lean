module

public import EthLib.Consensus.Proofs.Transition.Totality.RunFromAltair
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds

/-!
# Proofs: quiet-run totality hypotheses from Electra through Fulu

Extends quiet-run totality hypotheses from Electra through Fulu, before the Gloas fork epoch.

Tracks a compounding validator funded to stay at the Electra maximum effective balance.

Source: [EIP-7251][eip7251] and [EIP-7594][eip7594].

[eip7251]: https://eips.ethereum.org/EIPS/eip-7251
[eip7594]: https://eips.ethereum.org/EIPS/eip-7594
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus.EpochStage
open EthLib.Consensus.EpochTrace EthLib.Cryptography.Bls EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- Per-epoch balance loss upper bound at effective balance `cap` and score bound `score`. -/
def capPenaltyOf (preset : Preset) (config : Config) (cap : Gwei) (score : Nat) : Nat :=
  cap.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt) +
    cap.toNat * score /
      (config.INACTIVITY_SCORE_BIAS.toNat * min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
        preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)

/-- Cumulative balance loss upper bound at effective balance `cap` over `epochs` epochs. -/
def capDrainOf (preset : Preset) (config : Config) (cap : Gwei) (scoreStart : Nat) :
    Nat → Nat
  | 0 => 0
  | epochs + 1 => capDrainOf preset config cap scoreStart epochs +
      capPenaltyOf preset config cap (scoreStart + config.INACTIVITY_SCORE_BIAS.toNat *
    (epochs + 1))

/-- The cumulative drain at `cap` is monotone in the number of epochs. -/
private theorem capDrainOf_mono (preset : Preset) (config : Config) (cap : Gwei) (scoreStart : Nat)
    {fewer more : Nat} (le : fewer ≤ more) :
    capDrainOf preset config cap scoreStart fewer ≤ capDrainOf preset config cap scoreStart more :=
    by
  induction more with
  | zero => rw [Nat.le_zero.mp le]
  | succ more ih =>
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · exact Nat.le_refl _

/-- Closed-form upper bound for `capDrainOf` matching `Preset.capDrain_le`. -/
private theorem capDrainOf_le (preset : Preset) (config : Config) (cap : Gwei)
    -- Premise.
    (scoreStart epochs : Nat) :
    -- Result.
    capDrainOf preset config cap scoreStart epochs ≤
      epochs * (cap.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt)) +
      cap.toNat * (epochs * scoreStart +
          config.INACTIVITY_SCORE_BIAS.toNat * (epochs * (epochs + 1) / 2)) /
        (config.INACTIVITY_SCORE_BIAS.toNat *
          min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
            preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat) := by
  induction epochs with
  | zero => simp [capDrainOf]
  | succ epochs ih =>
    simp only [capDrainOf, capPenaltyOf]
    generalize config.INACTIVITY_SCORE_BIAS.toNat *
      min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
        preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat = divisor at ih ⊢
    have steps :
        (epochs + 1) * (epochs + 1 + 1) / 2 = epochs * (epochs + 1) / 2 + (epochs + 1) := by
      have double :
          (epochs + 1) * (epochs + 1 + 1) = epochs * (epochs + 1) + (epochs + 1) * 2 := by
        rw [Nat.mul_comm, Nat.succ_mul, Nat.succ_mul]
        omega
      rw [double, Nat.add_mul_div_right _ _ (by omega)]
    have split : cap.toNat * (epochs * scoreStart +
          config.INACTIVITY_SCORE_BIAS.toNat * (epochs * (epochs + 1) / 2)) / divisor +
        cap.toNat * (scoreStart + config.INACTIVITY_SCORE_BIAS.toNat * (epochs + 1)) / divisor ≤
        (cap.toNat * (epochs * scoreStart +
          config.INACTIVITY_SCORE_BIAS.toNat * (epochs * (epochs + 1) / 2)) +
        cap.toNat * (scoreStart + config.INACTIVITY_SCORE_BIAS.toNat * (epochs + 1))) / divisor :=
      Nat.div_add_div_le_add_div
    rw [← Nat.mul_add] at split
    have regroup : (epochs + 1) * scoreStart + config.INACTIVITY_SCORE_BIAS.toNat *
        (epochs * (epochs + 1) / 2 + (epochs + 1)) = epochs * scoreStart +
          config.INACTIVITY_SCORE_BIAS.toNat * (epochs * (epochs + 1) / 2) +
          (scoreStart + config.INACTIVITY_SCORE_BIAS.toNat * (epochs + 1)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    rw [steps, regroup, Nat.succ_mul]
    omega

/-- A balance funded for `total` epochs covers one more step at `cap`. -/
private theorem funded_next_of {cap : Gwei} {scoreStart epochs total balance left : Nat}
    (more : epochs + 1 ≤ total)
    (funded : cap.toNat + capDrainOf preset config cap scoreStart total ≤ balance)
    (held : balance ≤ left + capDrainOf preset config cap scoreStart epochs) :
    cap.toNat + capPenaltyOf preset config cap
        (scoreStart + config.INACTIVITY_SCORE_BIAS.toNat * epochs +
          config.INACTIVITY_SCORE_BIAS.toNat) ≤ left := by
  have grown := capDrainOf_mono preset config cap scoreStart more
  simp only [capDrainOf, Nat.mul_succ, ← Nat.add_assoc] at grown
  omega

/-- A slot whose successor starts an epoch moves to the next epoch within the run. -/
private theorem crossing_of {slot limit epochLength : Nat} (within : slot + 1 ≤ limit)
    (last : (slot + 1) % epochLength = 0) :
    (slot + 1) / epochLength = slot / epochLength + 1 ∧
      (slot + 1) / epochLength ≤ limit / epochLength := by
  rcases Nat.eq_zero_or_pos epochLength with zero | _
  · rw [zero, Nat.mod_zero] at last
    omega
  · exact ⟨Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero last), Nat.div_le_div_right within⟩

/-- A compounding active unslashed validator at the Electra effective-balance cap. -/
structure AtCapElectra (preset : Preset) (epoch : Epoch) (validator : Validator) : Prop where
  unslashed : validator.slashed = false
  queued : validator.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH
  active : validator.activationEpoch ≤ epoch
  staying : validator.exitEpoch = FAR_FUTURE_EPOCH
  compounding : hasCompoundingWithdrawalCredential validator = true
  capped : validator.effectiveBalance = preset.MAX_EFFECTIVE_BALANCE_ELECTRA

/-- `AtCapElectra` persists to any later epoch. -/
private theorem AtCapElectra.mono {epoch later : Epoch} {validator : Validator}
    (atCap : AtCapElectra preset epoch validator) (le : epoch.toNat ≤ later.toNat) :
    AtCapElectra preset later validator :=
  ⟨atCap.unslashed, atCap.queued,
    UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp atCap.active) le),
    atCap.staying, atCap.compounding, atCap.capped⟩

/-- Folding reward/penalty deltas loses at most the sum of penalties at index `i`. -/
private theorem foldlM_penalties_le {i : Nat} :
    ∀ (deltas : List RewardsAndPenalties) (start result : Gwei),
      deltas.foldlM (fun balance delta => (addChecked balance (delta.rewards.getD i 0)).map
          fun raised => saturatingSub raised (delta.penalties.getD i 0)) start = .ok result →
        start.toNat ≤ result.toNat +
      (deltas.map fun delta => (delta.penalties.getD i 0).toNat).sum :=
    by
  intro deltas
  induction deltas with
  | nil =>
    intro start result computed
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | cons delta rest ih =>
    intro start result computed
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, folded⟩ := computed
    cases added : addChecked start (delta.rewards.getD i 0) with
    | error => simp only [added, Except.map, reduceCtorEq] at first
    | ok raised =>
      simp only [added, Except.map, Except.ok.injEq] at first
      subst first
      have sum := (addChecked_ok_iff.mp added).2
      have later := ih _ _ folded
      rw [toNat_saturatingSub] at later
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Base reward upper bound for any validator with effective balance at most `cap`. -/
private theorem baseReward_le_of_cap (altair : .altair ≤ fork) {s : BeaconState preset fork}
    {total base cap : Gwei}
    -- Premise.
    (totalOk : getTotalActiveBalance s = .ok total) {i : Nat}
    {validator : Validator}
    -- Premise.
    (found : s.validators.data[i]? = some validator)
    -- Premise.
    (within : s.RegistryWithinLimit)
    -- Premise.
    (ebLe : validator.effectiveBalance ≤ cap)
    -- Premise.
    (baseOk : getBaseReward s total i.toUInt64 = .ok base) :
    -- Result.
    base.toNat ≤ cap.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt) := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have read := getValidator_toUInt64 within.indexable inside
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
  rw [found] at read
  simp only [getBaseReward, bind_ok_iff, read, altair, ↓reduceIte, liftArith, mapError_ok_iff,
    Except.ok.injEq, exists_eq_left'] at baseOk
  obtain ⟨increments, incOk, per, perOk, multiplied⟩ := baseOk
  simp only [getBaseRewardPerIncrement, liftArith, mapError_ok_iff, bind_ok_iff] at perOk
  obtain ⟨product, productOk, divided⟩ := perOk
  have low := UInt64.le_iff_toNat_le.mp (le_getTotalBalance (getTotalActiveBalance_ok totalOk))
  rw [(mulChecked_ok_iff.mp multiplied).2, (divChecked_ok_iff.mp incOk).2]
  rw [divChecked_ok_iff, toNat_integerSquareroot] at divided
  rw [(mulChecked_ok_iff.mp productOk).2] at divided
  rw [divided.2]
  have ebDiv : validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      cap.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp ebLe)
  rcases Nat.eq_zero_or_pos preset.EFFECTIVE_BALANCE_INCREMENT.toNat with zero | positive
  · simp [zero]
  · exact Nat.mul_le_mul ebDiv
      (Nat.div_le_div_left (Nat.sqrt_le_sqrt low) (Nat.sqrt_pos.mpr positive))

/-- Flag penalty upper bound for any validator with effective balance at most `cap`. -/
private theorem flagPenalty_le_of_cap (altair : .altair ≤ fork) {s : BeaconState preset fork}
    -- Premise.
    (within : s.RegistryWithinLimit) {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {rewards penalties : Array Gwei}
    -- Premise.
    (computed : getFlagIndexDeltas s altair flagIndex = .ok { rewards, penalties }) {i : Nat}
    {validator : Validator} {cap : Gwei}
    -- Premise.
    (found : s.validators.data[i]? = some validator)
    -- Premise.
    (ebLe : validator.effectiveBalance ≤ cap) :
    -- Result.
    (penalties.getD i 0).toNat ≤
      cap.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt) *
        PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat / WEIGHT_DENOMINATOR.toNat := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨participating, _, total, _, _, totalOk, each⟩ :=
    getFlagIndexDeltas_getD within.indexable computed
  obtain ⟨eligible, -, absent, present⟩ := each i inside
  cases eligible
  · rw [(absent rfl).2]
    exact Nat.zero_le _
  obtain ⟨base, baseOk, set, unset⟩ := present rfl
  have bounded := baseReward_le_of_cap altair totalOk found within ebLe baseOk
  by_cases member : i.toUInt64 ∈ participating
  · obtain ⟨_, _, _, zero⟩ := set member
    rw [zero]
    exact Nat.zero_le _
  · rw [(unset member).2]
    split
    · exact Nat.zero_le _
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ bounded)

/-- Inactivity penalty upper bound for any validator with effective balance at most `cap`. -/
private theorem inactivityPenalty_le_of_cap (altair : .altair ≤ fork) {s : BeaconState preset fork}
    -- Premise.
    (within : s.RegistryWithinLimit)
    -- Premise.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    {rewards penalties : Array Gwei}
    -- Premise.
    (computed : getInactivityPenaltyDeltas config s = .ok { rewards, penalties }) {i : Nat}
    {validator : Validator} {cap : Gwei}
    -- Premise.
    (found : s.validators.data[i]? = some validator)
    -- Premise.
    (ebLe : validator.effectiveBalance ≤ cap) {bound : Nat}
    -- Premise.
    (scored : ∀ score ∈ (s.inactivityScores altair).data, score.toNat ≤ bound) :
    -- Result.
    (penalties.getD i 0).toNat ≤ cap.toNat * bound /
      (config.INACTIVITY_SCORE_BIAS.toNat * min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
        preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat) := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨matching, _, each⟩ :=
    getInactivityPenaltyDeltas_getD_of_altair altair within.indexable computed
  obtain ⟨eligible, _, _, exempt, pays⟩ := each i inside
  by_cases owed : eligible = true ∧ i.toUInt64 ∉ matching
  · obtain ⟨score, scoreOk, penalty⟩ := pays owed.1 owed.2
    rw [penalty]
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
    rw [found]
    have low := scored score (Array.mem_of_getElem? scoreOk)
    have ebNat := UInt64.le_iff_toNat_le.mp ebLe
    have least : min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
        preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat ≤
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat := by
      simp only [parameters, ge_iff_le]
      split
      · exact Nat.min_le_right _ _
      · exact Nat.min_le_left _ _
    rcases Nat.eq_zero_or_pos config.INACTIVITY_SCORE_BIAS.toNat with zero | biased
    · simp [zero]
    · exact Nat.div_le_div (Nat.mul_le_mul ebNat low) (Nat.mul_le_mul_left _ least)
        (Nat.ne_of_gt (Nat.mul_pos biased quotients))
  · rw [exempt (by cases eligible <;> simp_all)]
    exact Nat.zero_le _

/-- From Altair before Gloas, `processRewardsAndPenalties` loses at most `capPenaltyOf`. -/
private theorem rewards_atCap_of_cap (altair : .altair ≤ fork) (beforeGloas : fork < .glamsterdam)
    -- Premise.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    {s t : BeaconState preset fork}
    -- Premise.
    (computed : processRewardsAndPenalties config s = .ok t)
    {i : Nat} {validator : Validator} {balance cap : Gwei} {bound : Nat}
    -- Premise.
    (found : s.validators.data[i]? = some validator)
    -- Premise.
    (ebLe : validator.effectiveBalance ≤ cap)
    -- Premise.
    (held : s.balances.data[i]? = some balance)
    -- Premise.
    (scored : ∀ score ∈ (s.inactivityScores altair).data, score.toNat ≤ bound) :
    -- Result.
    ∃ left, t.balances.data[i]? = some left ∧
      balance.toNat ≤ left.toNat + capPenaltyOf preset config cap bound := by
  by_cases genesis : getCurrentEpoch s = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis, Except.ok.injEq] at computed
    subst computed
    exact ⟨balance, held, Nat.le_add_right _ _⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have within : s.RegistryWithinLimit := s.validators.size_le beforeGloas
  obtain ⟨flagDeltas, ⟨rewards, penalties⟩, flagged, penalized, applied⟩ :=
    processRewardsAndPenalties_balances_of_altair altair genesis computed
  obtain ⟨atIndex, chained, -⟩ := applied i
  refine ⟨_, by rw [atIndex inside, held]; rfl, ?_⟩
  have lower := foldlM_penalties_le _ _ _ (chained inside balance held)
  have whole : List.finRange PARTICIPATION_FLAG_WEIGHTS.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
  rw [whole] at flagged
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at flagged
  obtain ⟨⟨_, p0⟩, d0, _, ⟨⟨_, p1⟩, d1, _, ⟨⟨_, p2⟩, d2, _, rfl, rfl⟩, rfl⟩, rfl⟩ := flagged
  have bounded0 := flagPenalty_le_of_cap altair within d0 found ebLe
  have bounded1 := flagPenalty_le_of_cap altair within d1 found ebLe
  have bounded2 := flagPenalty_le_of_cap altair within d2 found ebLe
  have inactive := inactivityPenalty_le_of_cap altair within quotients penalized found ebLe scored
  have weight0 : PARTICIPATION_FLAG_WEIGHTS[(⟨0, by decide⟩ :
      Fin PARTICIPATION_FLAG_WEIGHTS.length)].toNat = 14 := rfl
  have weight1 : PARTICIPATION_FLAG_WEIGHTS[(⟨1, by decide⟩ :
      Fin PARTICIPATION_FLAG_WEIGHTS.length)].toNat = 26 := rfl
  have weight2 : PARTICIPATION_FLAG_WEIGHTS[(⟨2, by decide⟩ :
      Fin PARTICIPATION_FLAG_WEIGHTS.length)].toNat = 14 := rfl
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  rw [weight0, denominator] at bounded0
  rw [weight1, denominator] at bounded1
  rw [weight2, denominator] at bounded2
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at lower ⊢
  unfold capPenaltyOf
  generalize cap.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
    (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt) = base at *
  omega

/-- From Electra, `processRegistryUpdates` preserves a validator, registry size, and pending d. -/
private theorem registry_preserved_electra (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork}
    -- Premise.
    (computed : processRegistryUpdates config s = .ok t)
    {i : Nat} {validator : Validator}
    -- Premise.
    (found : s.validators.data[i]? = some validator)
    -- Premise.
    (queued : validator.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH)
    -- Premise.
    (active : validator.activationEpoch ≤ getCurrentEpoch s)
    -- Premise.
    (aboveEjection : config.EJECTION_BALANCE < validator.effectiveBalance) :
    -- Result.
    t.validators.data[i]? = some validator ∧
      t.validators.data.size = s.validators.data.size ∧
      t.pendingDeposits = s.pendingDeposits := by
  have other {b : BeaconState preset fork} {j : Nat} (inside : j < b.validators.data.size)
      (v : Validator) (different : j ≠ i) :
      (b.putValidator j inside v).validators.data[i]? = b.validators.data[i]? := by
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    exact Array.getElem?_set_ne inside different
  have putSize {b : BeaconState preset fork} {j : Nat} (inside : j < b.validators.data.size)
      (v : Validator) :
      (b.putValidator j inside v).validators.data.size = b.validators.data.size := by
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Array.size_set]
  simp only [processRegistryUpdates, electra, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨actEpoch, actEpochOk, folded⟩ := computed
  have curLtFar : getCurrentEpoch s < FAR_FUTURE_EPOCH := by
    have hact := mapError_ok_iff.mp actEpochOk
    unfold computeActivationExitEpoch at hact
    simp only [bind_ok_iff] at hact
    obtain ⟨e1, h1, _⟩ := hact
    have h1' := (addChecked_ok_iff.mp h1).1
    rw [UInt64.toNat_one] at h1'
    rw [UInt64.lt_iff_toNat_lt]
    change (getCurrentEpoch s).toNat < 2 ^ 64 - 1
    omega
  have actNeFar : validator.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro h
    rw [h] at active
    exact UInt64.not_le.mpr curLtFar active
  have inv := foldlM_ok_invariant (fun b : BeaconState preset fork =>
    b.validators.data[i]? = some validator ∧ b.slot = s.slot ∧
      b.validators.data.size = s.validators.data.size ∧ b.pendingDeposits = s.pendingDeposits)
    (fun b j b' ⟨kept, slotEq, szEq, depEq⟩ ok => ?_) ⟨found, rfl, rfl, rfl⟩ folded
  · exact ⟨inv.1, inv.2.2.1, inv.2.2.2⟩
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨read, readOk, rest⟩ := ok
  by_cases same : j = i
  · subst same
    simp only [getValidatorAt, kept, Except.ok.injEq] at readOk
    subst readOk
    have notQ : isEligibleForActivationQueue preset fork validator = false := by
      simp [isEligibleForActivationQueue, queued]
    have notLow : ¬ validator.effectiveBalance ≤ config.EJECTION_BALANCE :=
      UInt64.not_le.mpr aboveEjection
    have notAct : isEligibleForActivation b validator = false := by
      simp [isEligibleForActivation, actNeFar]
    simp only [notQ, Bool.false_eq_true, ↓reduceIte, notLow, decide_false, Bool.and_false,
      notAct, pure, Except.pure, Except.ok.injEq] at rest
    subst rest
    exact ⟨kept, slotEq, szEq, depEq⟩
  · split at rest
    · simp only [bind_ok_iff, liftAccessor_ok] at rest
      obtain ⟨_, _, setOk⟩ := rest
      obtain ⟨inside, rfl⟩ := setValidatorAt_ok setOk
      exact ⟨by rw [other inside _ same]; exact kept, slotEq, by rw [putSize]; exact szEq, depEq⟩
    · split at rest
      · simp only [bind_ok_iff, liftAccessor_ok] at rest
        obtain ⟨position, positionOk, exited⟩ := rest
        have named := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp positionOk)).2
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, setOk⟩⟩ := initiateValidatorExit_ok exited
        · exact ⟨kept, slotEq, szEq, depEq⟩
        · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
          obtain ⟨inside, rfl⟩ := setValidator_ok setOk
          exact ⟨by rw [other inside _ (named ▸ same)]; exact kept, slotEq,
            by rw [putSize]; exact szEq, depEq⟩
      · split at rest
        · obtain ⟨inside, rfl⟩ := setValidatorAt_ok (liftAccessor_ok.mp rest)
          exact ⟨by rw [other inside _ same]; exact kept, slotEq, by rw [putSize]; exact szEq,
    depEq⟩
        · simp only [pure, Except.pure, Except.ok.injEq] at rest
          subst rest
          exact ⟨kept, slotEq, szEq, depEq⟩

/-- From Electra before Gloas, `processSlashings` preserves an unslashed validator's balance. -/
private theorem slashings_preserved_electra (electra : .pectra ≤ fork)
    (beforeGloas : fork < .glamsterdam) {s t : BeaconState preset fork}
    (computed : processSlashings s = .ok t) {i : Nat} {validator : Validator}
    (found : s.validators.data[i]? = some validator) (unslashed : validator.slashed = false) :
    t.balances.data[i]? = s.balances.data[i]? := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have within : s.RegistryWithinLimit := s.validators.size_le beforeGloas
  obtain ⟨_, _, _, _, each⟩ :=
    processSlashings_balances_of_electra electra within.indexable computed
  obtain ⟨other, otherFound, lowered⟩ := (each i).1 inside
  rw [found, Option.some.injEq] at otherFound
  subst otherFound
  rw [lowered]
  have notDue : ¬ SlashingPenaltyDue preset (getCurrentEpoch s) validator := by
    simp [SlashingPenaltyDue, unslashed]
  simp only [notDue, ↓reduceIte]
  cases s.balances.data[i]? <;> rfl

/-- `passPendingDeposits` on an empty deposit list returns immediately without changes. -/
private theorem passPendingDeposits_nil {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} {s : BeaconState preset fork} {processed : Gwei} {count : Nat}
    {postponed : Array PendingDeposit} {deposits : List PendingDeposit}
    -- Premise.
    (hnil : deposits = [])
    {pass : { p : PendingDepositsPass preset fork //
      p.rest.length + p.postponed.size ≤ deposits.length + postponed.size }}
    -- Premise.
    (h : passPendingDeposits config checks stop nextEpoch available s processed count
      postponed deposits = .ok pass) :
    -- Result.
    pass.1 = { state := s, rest := [], postponed, processed, churnReached := false } := by
  subst hnil
  simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at h
  exact (congrArg Subtype.val h).symm

/-- From Electra, `processPendingDeposits` on an empty queue preserves validators and balances. -/
private theorem pendingDeposits_empty_preserved (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork}
    (computed : processPendingDeposits config checks s electra = .ok t)
    (empty : (s.pendingDeposits electra).data = #[]) :
    t.validators = s.validators ∧ t.balances = s.balances ∧ t.slot = s.slot ∧
      (t.pendingDeposits electra).data = #[] ∧
      t.pendingConsolidations = s.pendingConsolidations := by
  simp only [processPendingDeposits, bind_ok_iff] at computed
  obtain ⟨_, _, _, _, _, _, _, _, ⟨p, hp_bound⟩, hpass, hrest⟩ := computed
  have hp : p = ⟨s, [], #[], 0, false⟩ := passPendingDeposits_nil (by simp [empty]) hpass
  subst hp
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at hrest
  obtain ⟨_, rfl, ht⟩ := hrest
  rw [← ht]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- From Electra, `processPendingConsolidations` on an empty queue preserves state fields. -/
private theorem pendingConsolidations_empty_preserved (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork}
    -- Premise.
    (computed : processPendingConsolidations s electra = .ok t)
    -- Premise.
    (empty : (s.pendingConsolidations electra).data = #[]) :
    -- Result.
    t.validators = s.validators ∧ t.balances = s.balances ∧ t.slot = s.slot ∧
      t.pendingDeposits = s.pendingDeposits ∧
      (t.pendingConsolidations electra).data = #[] ∧
      t.depositBalanceToConsume = s.depositBalanceToConsume := by
  simp only [processPendingConsolidations, bind_ok_iff] at computed
  obtain ⟨_, _, pair, hpair, ht⟩ := computed
  rw [empty, Array.toList_empty] at hpair
  simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at hpair
  subst hpair
  simp only [pure, Except.pure, Except.ok.injEq] at ht
  rw [← ht]
  exact ⟨rfl, rfl, rfl, rfl, by simp [empty], rfl⟩

/-- From Electra, `processEffectiveBalanceUpdates` keeps a compounding validator at the cap. -/
private theorem effective_atCap_electra (electra : .pectra ≤ fork)
    -- Premise.
    (aligned : MaxEffectiveBalancesAligned preset)
    {s t : BeaconState preset fork}
    -- Premise.
    (computed : processEffectiveBalanceUpdates s = .ok t)
    {i : Nat} {validator : Validator} {balance : Gwei}
    -- Premise.
    (found : s.validators.data[i]? = some validator)
    -- Premise.
    (compounding : hasCompoundingWithdrawalCredential validator = true)
    -- Premise.
    (capped : validator.effectiveBalance = preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- Premise.
    (held : s.balances.data[i]? = some balance)
    -- Premise.
    (high : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ balance.toNat) :
    -- Result.
    t.validators.data[i]? = some validator := by
  obtain ⟨effectiveBalance, updated, scalar⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq computed found held
  simp only [maxEffectiveBalanceAtFork, electra, ↓reduceIte, getMaxEffectiveBalance,
    compounding] at scalar
  rw [updated]
  have whole : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
    have := congrArg UInt64.toNat aligned.2.2
    rwa [UInt64.toNat_mod] at this
  have rounded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤
      balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT := by
    rw [UInt64.le_iff_toNat_le, Base.Uint64.toNat_sub_mod]
    simpa only [whole, Nat.sub_zero] using
      Base.rounded_mono preset.EFFECTIVE_BALANCE_INCREMENT.toNat high
  have same : effectiveBalance = validator.effectiveBalance := by
    rcases updatedEffectiveBalance_cases scalar with kept | rfl
    · exact kept
    · rw [capped]
      apply UInt64.toNat_inj.mp
      change (if balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT ≤
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA then
        balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT else
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA).toNat = preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
      split
      · exact Nat.le_antisymm (UInt64.le_iff_toNat_le.mp ‹_›) (UInt64.le_iff_toNat_le.mp rounded)
      · rfl
  rw [same]

/-- Frame preservation for the non-mutating epoch stages in Electra and Fulu. -/
private def SameQueues (electra : .pectra ≤ fork) (s t : BeaconState preset fork) : Prop :=
  t.validators = s.validators ∧ t.balances = s.balances ∧ t.slot = s.slot ∧
    (t.pendingDeposits electra).data = (s.pendingDeposits electra).data ∧
    (t.pendingConsolidations electra).data = (s.pendingConsolidations electra).data

/-- A successful sync-committee update changes at most the two sync-committee fields. -/
private theorem processSyncCommitteeUpdates_cases {during : .altair ≤ fork}
    {s t : BeaconState preset fork}
    (computed : processSyncCommitteeUpdates s during = .ok t) :
    t = s ∨ ∃ drawn,
      t = { s with
            currentSyncCommittee := fun _ => s.nextSyncCommittee during
            nextSyncCommittee := fun _ => Serialization.Ssz.Rooted.of drawn } := by
  unfold processSyncCommitteeUpdates at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨nextEpoch, _, rest⟩ := computed
  by_cases hmod : nextEpoch % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0
  · simp only [hmod, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨drawn, _, rfl⟩ := rest
    exact Or.inr ⟨drawn, rfl⟩
  · simp only [hmod, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest
    exact Or.inl rest.symm

/-- Non-mutating epoch stages in Electra and Fulu keep validators, balances, slot, and queues. -/
private theorem sameQueues_action (electra : .pectra ≤ fork) (beforeGloas : fork < .glamsterdam)
    {stage : EpochStage} (member : stage ∈ [.eth1Reset, .payments, .slashingsReset,
      .randaoReset, .history, .participation, .syncCommittees, .proposerLookahead])
    {s t : BeaconState preset fork} (computed : action config checks stage s = .ok t) :
    SameQueues electra s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have notGloas : ¬ Fork.glamsterdam ≤ fork := Nat.not_le_of_lt beforeGloas
  have edge := action_cases.mp computed
  cases stage <;> simp only [Edge] at edge <;> try (simp at member; done)
  case eth1Reset =>
    rw [processEth1DataReset_frame edge]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case payments =>
    simp only [notGloas, ↓reduceDIte] at edge
    subst edge
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case history =>
    simp only [capella, ↓reduceDIte] at edge
    obtain ⟨-, -, hsum⟩ := processHistoricalSummariesUpdate_eq edge
    split at hsum
    · obtain ⟨_, _, _, _, _, hkept⟩ := hsum
      exact ⟨congrArg (·.validators) hkept, congrArg (·.balances) hkept,
        congrArg (·.slot) hkept,
        congrArg (fun st => (st.pendingDeposits electra).data) hkept,
        congrArg (fun st => (st.pendingConsolidations electra).data) hkept⟩
    · subst hsum
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case participation =>
    simp only [altair, ↓reduceDIte] at edge
    subst edge
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case syncCommittees =>
    have during : .altair ≤ fork := altair
    simp only [during] at edge
    rcases processSyncCommitteeUpdates_cases edge with rfl | ⟨_, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- In Electra or Fulu with empty queues, `readyStages` keeps keys, queues, and a cap validator. -/
private theorem run_readyStages_atCap_electra (electra : .pectra ≤ fork)
    -- Premise.
    (beforeGloas : fork < .glamsterdam)
    -- Premise.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Premise.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- Premise.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    {state ready : BeaconState preset fork}
    -- Premise.
    (computed : run (action config checks) readyStages state = .ok ready)
    -- Premise.
    (emptyDep : (state.pendingDeposits electra).data = #[])
    -- Premise.
    (emptyCon : (state.pendingConsolidations electra).data = #[])
    {index : Nat} {validator : Validator} {balance : Gwei} {bound : Nat}
    -- Premise.
    (found : state.validators.data[index]? = some validator)
    -- Premise.
    (atCap : AtCapElectra preset (getCurrentEpoch state) validator)
    -- Premise.
    (held : state.balances.data[index]? = some balance)
    -- Premise.
    (scored : ∀ score ∈ (state.inactivityScores (Nat.le_trans (by decide) electra)).data,
      score.toNat ≤ bound)
    -- Premise.
    (funded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      capPenaltyOf preset config preset.MAX_EFFECTIVE_BALANCE_ELECTRA
    -- Premise.
        (bound + config.INACTIVITY_SCORE_BIAS.toNat) ≤ balance.toNat) :
    -- Result.
    validatorKeys ready = validatorKeys state ∧
      (ready.pendingDeposits electra).data = #[] ∧
      (ready.pendingConsolidations electra).data = #[] ∧
      ready.validators.data[index]? = some validator ∧
      ∃ left, ready.balances.data[index]? = some left ∧
        balance.toNat ≤ left.toNat +
          capPenaltyOf preset config preset.MAX_EFFECTIVE_BALANCE_ELECTRA
            (bound + config.INACTIVITY_SCORE_BIAS.toNat) := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  have trace := run_ok_iff.mp computed
  change EpochTrace _ [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset,
    .pendingDeposits, .pendingConsolidations, .payments, .effectiveBalances, .slashingsReset,
    .randaoReset, .history, .participation] _ _ at trace
  cases trace; rename_i s1 e1 trace
  cases trace; rename_i s2 e2 trace
  cases trace; rename_i s3 e3 trace
  cases trace; rename_i s4 e4 trace
  cases trace; rename_i s5 e5 trace
  cases trace; rename_i s6 e6 trace
  cases trace; rename_i s7 e7 trace
  cases trace; rename_i s8 e8 trace
  cases trace; rename_i s9 e9 trace
  cases trace; rename_i s10 e10 trace
  cases trace; rename_i s11 e11 trace
  cases trace; rename_i s12 e12 trace
  cases trace; rename_i s13 e13 trace
  cases trace; rename_i e14 trace
  cases trace
  have j1 := processJustificationAndFinalization_eq (action_cases.mp e1)
  have v1 : s1.validators = state.validators := by rw [j1]
  have b1 : s1.balances = state.balances := by rw [j1]
  have t1 : s1.slot = state.slot := by rw [j1]
  have scores1 : s1.inactivityScores = state.inactivityScores := by rw [j1]
  have dep1 : s1.pendingDeposits = state.pendingDeposits := by rw [j1]
  have con1 : s1.pendingConsolidations = state.pendingConsolidations := by rw [j1]
  have i2 : processInactivityUpdates config s1 altair = .ok s2 := by
    simpa only [Edge, altair, ↓reduceDIte] using action_cases.mp e2
  have f2 := processInactivityUpdates_frame i2
  have v2 : s2.validators = s1.validators := by rw [f2]
  have b2 : s2.balances = s1.balances := by rw [f2]
  have t2 : s2.slot = s1.slot := by rw [f2]
  have dep2 : s2.pendingDeposits = s1.pendingDeposits := by rw [f2]
  have con2 : s2.pendingConsolidations = s1.pendingConsolidations := by rw [f2]
  have scored2 := processInactivityUpdates_scoreBound i2 (by rw [scores1]; exact scored)
  have r3 : processRewardsAndPenalties config s2 = .ok s3 := action_cases.mp e3
  have f3 := processRewardsAndPenalties_frame r3
  have v3 : s3.validators = s2.validators := by rw [f3]
  have t3 : s3.slot = s2.slot := by rw [f3]
  have dep3 : s3.pendingDeposits = s2.pendingDeposits := by rw [f3]
  have con3 : s3.pendingConsolidations = s2.pendingConsolidations := by rw [f3]
  have found2 : s2.validators.data[index]? = some validator := by rw [v2, v1]; exact found
  have held2 : s2.balances.data[index]? = some balance := by rw [b2, b1]; exact held
  obtain ⟨left, held3, lost⟩ := rewards_atCap_of_cap (cap := preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    altair beforeGloas quotients r3 found2 (by rw [atCap.capped]; exact UInt64.le_refl _)
    held2 scored2
  have found3 : s3.validators.data[index]? = some validator := by rw [v3]; exact found2
  have r4 : processRegistryUpdates config s3 = .ok s4 := action_cases.mp e4
  have kept4 := processRegistryUpdates_kept r4
  have epoch3 : getCurrentEpoch s3 = getCurrentEpoch state := by
    unfold getCurrentEpoch; rw [t3, t2, t1]
  obtain ⟨found4, sz4, dep4⟩ := registry_preserved_electra electra r4 found3 atCap.queued
    (epoch3 ▸ atCap.active) (atCap.capped ▸ ejection)
  have keys4 : validatorKeys s4 = validatorKeys s3 := by
    have hpre := (frame_processRegistryUpdates r4).pubkeysPrefix
    exact (hpre.eq_of_length_le (by simp [validatorKeys, sz4])).symm
  have b4 : s4.balances = s3.balances := processRegistryUpdates_balances r4
  have con4 : s4.pendingConsolidations = s3.pendingConsolidations := kept4.2
  have r5 : processSlashings s4 = .ok s5 := action_cases.mp e5
  have f5 := processSlashings_frame r5
  have v5 : s5.validators = s4.validators := by rw [f5]
  have dep5 : s5.pendingDeposits = s4.pendingDeposits := by rw [f5]
  have con5 : s5.pendingConsolidations = s4.pendingConsolidations := by rw [f5]
  have held5 : s5.balances.data[index]? = some left := by
    rw [slashings_preserved_electra electra beforeGloas r5 found4 atCap.unslashed, b4]
    exact held3
  have same6 := sameQueues_action electra beforeGloas (by simp) e6
  have r7 : processPendingDeposits config checks s6 electra = .ok s7 := by
    simpa only [Edge, electra, ↓reduceDIte] using action_cases.mp e7
  have emptyDep6 : (s6.pendingDeposits electra).data = #[] := by
    rw [same6.2.2.2.1, dep5, dep4, dep3, dep2, dep1, emptyDep]
  obtain ⟨v7, b7, _, dep7, con7⟩ := pendingDeposits_empty_preserved electra r7 emptyDep6
  have r8 : processPendingConsolidations s7 electra = .ok s8 := by
    simpa only [Edge, electra, ↓reduceDIte] using action_cases.mp e8
  have emptyCon7 : (s7.pendingConsolidations electra).data = #[] := by
    rw [con7, same6.2.2.2.2, con5, con4, con3, con2, con1, emptyCon]
  obtain ⟨v8, b8, _, dep8, con8, _⟩ := pendingConsolidations_empty_preserved electra r8 emptyCon7
  have same9 := sameQueues_action electra beforeGloas (by simp) e9
  have r10 : processEffectiveBalanceUpdates s9 = .ok s10 := action_cases.mp e10
  have f10 := processEffectiveBalanceUpdates_frame r10
  have b10 : s10.balances = s9.balances := by rw [f10]
  have dep10 : s10.pendingDeposits = s9.pendingDeposits := by rw [f10]
  have con10 : s10.pendingConsolidations = s9.pendingConsolidations := by rw [f10]
  have keys10 : validatorKeys s10 = validatorKeys s9 := by
    have hpre := (mutatorEpochFrameLaws.toEpochStepLaws.epochEdge (by decide) e10).pubkeysPrefix
    have hsz := (loadKeptLaws.epochEdge (by decide) e10).1
    exact (hpre.eq_of_length_le (by simp [validatorKeys, hsz])).symm
  have found9 : s9.validators.data[index]? = some validator := by
    rw [same9.1, v8, v7, same6.1, v5]
    exact found4
  have held9 : s9.balances.data[index]? = some left := by
    rw [same9.2.1, b8, b7, same6.2.1]
    exact held5
  have high : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ left.toNat := by omega
  have found10 := effective_atCap_electra electra aligned r10 found9 atCap.compounding
    atCap.capped held9 high
  have same11 := sameQueues_action electra beforeGloas (by simp) e11
  have same12 := sameQueues_action electra beforeGloas (by simp) e12
  have same13 := sameQueues_action electra beforeGloas (by simp) e13
  have same14 := sameQueues_action electra beforeGloas (by simp) e14
  refine ⟨?_, ?_, ?_, ?_, left, ?_, lost⟩
  · unfold validatorKeys
    rw [same14.1, same13.1, same12.1, same11.1]
    change validatorKeys s10 = validatorKeys state
    rw [keys10]
    unfold validatorKeys
    rw [same9.1, v8, v7, same6.1, v5]
    change validatorKeys s4 = validatorKeys state
    rw [keys4]
    unfold validatorKeys
    rw [v3, v2, v1]
  · rw [same14.2.2.2.1, same13.2.2.2.1, same12.2.2.2.1, same11.2.2.2.1, dep10,
      same9.2.2.2.1, dep8, dep7]
  · rw [same14.2.2.2.2, same13.2.2.2.2, same12.2.2.2.2, same11.2.2.2.2, con10,
      same9.2.2.2.2, con8]
  · rw [same14.1, same13.1, same12.1, same11.1]
    exact found10
  · rw [same14.2.1, same13.2.1, same12.2.1, same11.2.1, b10]
    exact held9

/-- In Electra or Fulu with empty queues, `processEpoch` preserves keys, queues, and cap valid. -/
private theorem processEpoch_atCap_electra (electra : .pectra ≤ fork)
    -- Premise.
    (beforeGloas : fork < .glamsterdam)
    -- Premise.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Premise.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- Premise.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    {state after : BeaconState preset fork}
    -- Premise.
    (computed : processEpoch config checks state = .ok after)
    -- Premise.
    (emptyDep : (state.pendingDeposits electra).data = #[])
    -- Premise.
    (emptyCon : (state.pendingConsolidations electra).data = #[])
    {index : Nat} {validator : Validator} {balance : Gwei} {bound : Nat}
    -- Premise.
    (found : state.validators.data[index]? = some validator)
    -- Premise.
    (atCap : AtCapElectra preset (getCurrentEpoch state) validator)
    -- Premise.
    (held : state.balances.data[index]? = some balance)
    -- Premise.
    (scored : ∀ score ∈ (state.inactivityScores (Nat.le_trans (by decide) electra)).data,
      score.toNat ≤ bound)
    -- Premise.
    (funded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      capPenaltyOf preset config preset.MAX_EFFECTIVE_BALANCE_ELECTRA
    -- Premise.
        (bound + config.INACTIVITY_SCORE_BIAS.toNat) ≤ balance.toNat) :
    -- Result.
    validatorKeys after = validatorKeys state ∧
      (after.pendingDeposits electra).data = #[] ∧
      (after.pendingConsolidations electra).data = #[] ∧
      after.validators.data[index]? = some validator ∧
      ∃ left, after.balances.data[index]? = some left ∧
        balance.toNat ≤ left.toNat +
          capPenaltyOf preset config preset.MAX_EFFECTIVE_BALANCE_ELECTRA
            (bound + config.INACTIVITY_SCORE_BIAS.toNat) := by
  obtain ⟨ready, synced, head, e1, tail⟩ := processEpoch_cut .syncCommittees computed
  obtain ⟨keys, dep, con, kept, left, leftHeld, lost⟩ := run_readyStages_atCap_electra electra
    beforeGloas aligned ejection quotients (run_ok_iff.mpr head) emptyDep emptyCon found atCap
    held scored funded
  have same1 := sameQueues_action electra beforeGloas (by simp) e1
  cases tail; rename_i moved e2 tail
  have same2 := sameQueues_action electra beforeGloas (by simp) e2
  have last := tail.eq_of_lt_startsAt beforeGloas (by decide)
  refine ⟨?_, ?_, ?_, ?_, left, ?_, lost⟩
  · unfold validatorKeys
    rw [last, same2.1, same1.1]
    exact keys
  · rw [last, same2.2.2.2.1, same1.2.2.2.1, dep]
  · rw [last, same2.2.2.2.2, same1.2.2.2.2, con]
  · rw [last, same2.1, same1.1]
    exact kept
  · rw [last, same2.2.1, same1.2.1]
    exact leftHeld

/-- In Electra or Fulu before `GLOAS_FORK_EPOCH`, a due upgrade goes Electra -> Fulu and prese. -/
private theorem upgradeNext_electra_fulu {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- Premise.
    (electra : .pectra ≤ pre.fork)
    -- Premise.
    (beforeGloas : pre.fork < .glamsterdam)
    -- Premise.
    (early : pre.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < config.GLOAS_FORK_EPOCH.toNat)
    -- Premise.
    (due : upgradeDue config pre = true)
    -- Premise.
    (computed : upgradeNext config checks pre = .ok post) :
    -- Result.
    ∃ electra' : .pectra ≤ post.val.fork, post.val.fork < .glamsterdam ∧
      post.val.state.slot = pre.state.slot ∧
      post.val.state.validators.data = pre.state.validators.data ∧
      post.val.state.balances.data = pre.state.balances.data ∧
      (post.val.state.inactivityScores (Nat.le_trans (by decide) electra')).data =
        (pre.state.inactivityScores (Nat.le_trans (by decide) electra)).data ∧
      (post.val.state.pendingDeposits electra').data = (pre.state.pendingDeposits electra).data ∧
      (post.val.state.pendingConsolidations electra').data =
        (pre.state.pendingConsolidations electra).data := by
  obtain ⟨fork, state⟩ := pre
  dsimp only at electra beforeGloas early due computed
  cases fork
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨fuluState, fuluOk, rfl⟩ := computed
    unfold upgradeToFulu at fuluOk
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at fuluOk
    obtain ⟨_, _, rfl⟩ := fuluOk
    exact ⟨by dsimp only; decide, by dsimp only; decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case fusaka =>
    exfalso
    simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
      beq_iff_eq] at due
    have epoch : (computeEpochAtSlot preset state.slot).toNat =
        state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      simp [computeEpochAtSlot, UInt64.toNat_div]
    rw [due.2] at epoch
    omega
  all_goals first
    | exact absurd electra (by decide)
    | exact absurd beforeGloas (by decide)
    | (simp only [upgradeNext] at computed; cases computed)

/-- In Electra or Fulu before `GLOAS_FORK_EPOCH`, `processUpgrades` stays before Gloas and pre. -/
private theorem processUpgrades_electra_fulu {forked after : ForkedBeaconState preset}
    -- Premise.
    (electra : .pectra ≤ forked.fork)
    -- Premise.
    (beforeGloas : forked.fork < .glamsterdam)
    -- Premise.
    (early : forked.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < config.GLOAS_FORK_EPOCH.toNat)
    -- Premise.
    (computed : processUpgrades config checks forked = .ok after) :
    -- Result.
    ∃ electra' : .pectra ≤ after.fork, after.fork < .glamsterdam ∧
      after.state.slot = forked.state.slot ∧
      after.state.validators.data = forked.state.validators.data ∧
      after.state.balances.data = forked.state.balances.data ∧
      (after.state.inactivityScores (Nat.le_trans (by decide) electra')).data =
        (forked.state.inactivityScores (Nat.le_trans (by decide) electra)).data ∧
      (after.state.pendingDeposits electra').data = (forked.state.pendingDeposits electra).data ∧
      (after.state.pendingConsolidations electra').data =
        (forked.state.pendingConsolidations electra).data :=
  processUpgrades_induction_due (property := fun reached =>
      ∃ electra' : .pectra ≤ reached.fork, reached.fork < .glamsterdam ∧
        reached.state.slot = forked.state.slot ∧
        reached.state.validators.data = forked.state.validators.data ∧
        reached.state.balances.data = forked.state.balances.data ∧
        (reached.state.inactivityScores (Nat.le_trans (by decide) electra')).data =
          (forked.state.inactivityScores (Nat.le_trans (by decide) electra)).data ∧
        (reached.state.pendingDeposits electra').data =
          (forked.state.pendingDeposits electra).data ∧
        (reached.state.pendingConsolidations electra').data =
          (forked.state.pendingConsolidations electra).data)
    (fun due ⟨e1, b1, hslot, hv, hb, hs, hd, hc⟩ stepOk => by
      obtain ⟨e2, b2, ns, nv, nb, nsc, nd, nc⟩ :=
        upgradeNext_electra_fulu e1 b1 (by rw [hslot]; exact early) due stepOk
      exact ⟨e2, b2, ns.trans hslot, nv.trans hv, nb.trans hb, nsc.trans hs, nd.trans hd,
        nc.trans hc⟩)
    ⟨electra, beforeGloas, rfl, rfl, rfl, rfl, rfl, rfl⟩ computed

/-- Every due upgrade in Electra or Fulu before `GLOAS_FORK_EPOCH` satisfies `UpgradeDraws`. -/
private theorem upgradesPass_electra_fulu {forked reached : ForkedBeaconState preset}
    -- Premise.
    (passes : UpgradesPass config checks forked reached)
    -- Premise.
    (electra : .pectra ≤ forked.fork)
    -- Premise.
    (beforeGloas : forked.fork < .glamsterdam)
    -- Premise.
    (early : forked.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < config.GLOAS_FORK_EPOCH.toNat)
    -- Premise.
    (room : forked.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat +
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64 - 1)
    {index : Nat} {validator : Validator}
    -- Premise.
    (found : forked.state.validators.data[index]? = some validator)
    -- Premise.
    (atCap : AtCapElectra preset (getCurrentEpoch forked.state) validator)
    -- Premise.
    (dueReached : upgradeDue config reached = true) :
    -- Result.
    UpgradeDraws reached := by
  induction passes with
  | refl forked =>
    obtain ⟨fork, state⟩ := forked
    dsimp only at electra beforeGloas early room found atCap dueReached
    cases fork
    case pectra =>
      intro offset hle
      refine ⟨validator, Array.mem_of_getElem? found, ?_, ?_⟩
      · have hact := UInt64.le_iff_toNat_le.mp atCap.active
        have hcur := getCurrentEpoch_toNat state
        have hadd : (getCurrentEpoch state + offset.toUInt64).toNat =
            (getCurrentEpoch state).toNat + offset := by
          have hoff : offset.toUInt64.toNat = offset := by
            simp [Nat.toUInt64]
            omega
          rw [UInt64.toNat_add, hoff, Nat.mod_eq_of_lt]
          omega
        simp only [isActiveValidator, atCap.staying, Bool.and_eq_true, decide_eq_true_eq,
          UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, hadd]
        refine ⟨by omega, ?_⟩
        rw [show FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 from rfl]
        omega
      · rw [atCap.capped]
        simp only [drawCap, show Fork.pectra ≤ Fork.pectra from by decide, ↓reduceIte]
    case fusaka =>
      exfalso
      simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
        beq_iff_eq] at dueReached
      have epoch : (computeEpochAtSlot preset state.slot).toNat =
          state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
        simp [computeEpochAtSlot, UInt64.toNat_div]
      rw [dueReached.2] at epoch
      omega
    case bpo1 | bpo2 | bpo3 | bpo4 | bpo5 => exact True.intro
    all_goals first
      | exact absurd electra (by decide)
      | exact absurd beforeGloas (by decide)
  | @step f _ nx due computed _ rest =>
    obtain ⟨e2, b2, hslot, hv, _, _, _, _⟩ :=
      upgradeNext_electra_fulu electra beforeGloas early due computed
    have sameEpoch : getCurrentEpoch nx.val.state = getCurrentEpoch f.state := by
      unfold getCurrentEpoch; rw [hslot]
    exact rest e2 b2 (by rw [hslot]; exact early) (by rw [hslot]; exact room)
      (by rw [hv]; exact found) (sameEpoch.symm ▸ atCap) dueReached

/-- Tracked invariant along a quiet Electra-or-Fulu run with empty queues and a cap validator. -/
private structure TrackedElectra (config : Config) (origin index : Nat) (validator : Validator)
    (balance : Gwei) (scoreStart : Nat) (reached : ForkedBeaconState preset) : Prop where
  electra : .pectra ≤ reached.fork
  beforeGloas : reached.fork < .glamsterdam
  quiet : Quiet reached.state
  keys : KeysValid reached.state
  emptyDep : (reached.state.pendingDeposits electra).data = #[]
  emptyCon : (reached.state.pendingConsolidations electra).data = #[]
  found : reached.state.validators.data[index]? = some validator
  atCap : AtCapElectra preset (getCurrentEpoch reached.state) validator
  later : origin ≤ (getCurrentEpoch reached.state).toNat
  held : ∃ left, reached.state.balances.data[index]? = some left ∧
    balance.toNat ≤ left.toNat + capDrainOf preset config preset.MAX_EFFECTIVE_BALANCE_ELECTRA
      scoreStart ((getCurrentEpoch reached.state).toNat - origin)
  scored : ∀ score ∈ (reached.state.inactivityScores (Nat.le_trans (by decide) electra)).data,
    score.toNat ≤ scoreStart + config.INACTIVITY_SCORE_BIAS.toNat *
      ((getCurrentEpoch reached.state).toNat - origin)

/-- One slot in Electra or Fulu preserves `TrackedElectra`. -/
private theorem TrackedElectra.of_advanceSlot {fork : Fork}
    {state advanced : BeaconState preset fork} {origin index : Nat} {validator : Validator}
    {balance : Gwei} {scoreStart limit : Nat}
    -- Premise.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Premise.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- Premise.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- Premise.
    (funded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      capDrainOf preset config preset.MAX_EFFECTIVE_BALANCE_ELECTRA scoreStart
    -- Premise.
        (limit / preset.SLOTS_PER_EPOCH.toNat - origin) ≤ balance.toNat)
    -- Premise.
    (within : state.slot.toNat + 1 ≤ limit)
    -- Premise.
    (holds : TrackedElectra config origin index validator balance scoreStart ⟨fork, state⟩)
    -- Premise.
    (computed : advanceSlot config checks state = .ok advanced) :
    -- Result.
    TrackedElectra config origin index validator balance scoreStart ⟨fork, advanced⟩ := by
  have quiet := holds.quiet.of_advanceSlot computed
  have epochNow := getCurrentEpoch_toNat state
  have epochNext := getCurrentEpoch_toNat advanced
  rw [advanceSlot_slot computed] at epochNext
  obtain ⟨electra, beforeGloas, -, keys, emptyDep, emptyCon, found, atCap, later, held,
    scored⟩ := holds
  dsimp only at electra beforeGloas keys emptyDep emptyCon found atCap later held scored
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  have validators : advanced.validators = run.epoched.validators := by rw [advancedEq]
  have balances : advanced.balances = run.epoched.balances := by rw [advancedEq]
  have depEq : advanced.pendingDeposits = run.epoched.pendingDeposits := by rw [advancedEq]
  have conEq : advanced.pendingConsolidations = run.epoched.pendingConsolidations := by
    rw [advancedEq]
  have scores : ∀ a, (advanced.inactivityScores a).data = (run.epoched.inactivityScores a).data :=
    by
    subst advancedEq; exact fun _ => rfl
  obtain ⟨last, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases epochedOk
  · have lastNat : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      have := congrArg UInt64.toNat last
      simpa [UInt64.toNat_mod, run.next_toNat] using this
    obtain ⟨succ, bounded⟩ := crossing_of within lastNat
    obtain ⟨left, leftHeld, leftBound⟩ := held
    have fundedStep := funded_next_of (preset := preset) (config := config)
      (cap := preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
      (total := limit / preset.SLOTS_PER_EPOCH.toNat - origin) (by omega) funded leftBound
    obtain ⟨keysEq, dep', con', found', after, afterHeld, drop⟩ := processEpoch_atCap_electra
      electra beforeGloas aligned ejection quotients epochedOk emptyDep emptyCon found atCap
      leftHeld scored fundedStep
    have keysEpoched : KeysValid run.epoched := KeysValid.of_keys keysEq keys
    have moved : (getCurrentEpoch advanced).toNat - origin =
        (getCurrentEpoch state).toNat - origin + 1 := by omega
    refine ⟨electra, beforeGloas, quiet, ?_, ?_, ?_, ?_, atCap.mono (by dsimp only; omega),
      by dsimp only; omega, ⟨after, ?_, ?_⟩, ?_⟩ <;> dsimp only
    · rw [KeysValid, validators]; exact keysEpoched
    · rw [depEq]; exact dep'
    · rw [conEq]; exact con'
    · rw [validators]; exact found'
    · rw [balances]; exact afterHeld
    · rw [moved]
      simp only [capDrainOf, Nat.mul_succ, ← Nat.add_assoc]
      omega
    · intro score member
      rw [moved, Nat.mul_succ, ← Nat.add_assoc]
      have bound := processEpoch_scoreBound altair (by exact scored) epochedOk
      rw [scores altair] at member
      exact bound score member
  · rw [same] at validators balances depEq conEq scores
    have kept := nextSlot_epoch_of_inside run.next_toNat inside
    rw [run.next_toNat] at kept
    have sameEp : getCurrentEpoch advanced = getCurrentEpoch state :=
      UInt64.toNat_inj.mp (epochNext.trans (kept.trans epochNow.symm))
    refine ⟨electra, beforeGloas, quiet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp only <;> try rw [sameEp]
    · rw [KeysValid, validators]; exact keys
    · rw [depEq]; exact emptyDep
    · rw [conEq]; exact emptyCon
    · rw [validators]; exact found
    · exact atCap
    · exact later
    · rw [balances]; exact held
    · intro score member
      rw [scores] at member
      exact scored score member

/-- One slot across fork boundaries in Electra or Fulu before Gloas preserves `TrackedElectra`. -/
private theorem TrackedElectra.of_advanceSlotAcross {reached next : ForkedBeaconState preset}
    {origin index : Nat} {validator : Validator} {balance : Gwei} {scoreStart limit : Nat}
    -- Premise.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Premise.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- Premise.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- Premise.
    (funded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      capDrainOf preset config preset.MAX_EFFECTIVE_BALANCE_ELECTRA scoreStart
    -- Premise.
        (limit / preset.SLOTS_PER_EPOCH.toNat - origin) ≤ balance.toNat)
    -- Premise.
    (beforeGloasLim : limit / preset.SLOTS_PER_EPOCH.toNat < config.GLOAS_FORK_EPOCH.toNat)
    -- Premise.
    (within : reached.state.slot.toNat + 1 ≤ limit)
    -- Premise.
    (holds : TrackedElectra config origin index validator balance scoreStart reached)
    -- Premise.
    (computed : advanceSlotAcross config checks reached = .ok next) :
    -- Result.
    TrackedElectra config origin index validator balance scoreStart next ∧
      next.state.slot.toNat = reached.state.slot.toNat + 1 := by
  obtain ⟨fork, state⟩ := reached
  dsimp only at within computed
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have slot := advanceSlot_slot advancedOk
  obtain ⟨electra, beforeGloas, quiet, keys, emptyDep, emptyCon, found, atCap, later, held,
      scored⟩ := TrackedElectra.of_advanceSlot aligned ejection quotients funded within holds
        advancedOk
  dsimp only at electra beforeGloas quiet keys emptyDep emptyCon found atCap later held scored
  dsimp only at within slot
  obtain ⟨e', b', slotEq, validators, balances, scores, dep', con'⟩ :=
    processUpgrades_electra_fulu electra beforeGloas
      (Nat.lt_of_le_of_lt (Nat.div_le_div_right (by dsimp only; omega)) beforeGloasLim) upgraded
  dsimp only at slotEq validators balances scores dep' con'
  have sameEp : getCurrentEpoch next.state = getCurrentEpoch advanced := by
    unfold getCurrentEpoch; rw [slotEq]
  refine ⟨⟨e', b', Quiet.of_processUpgrades (forked := ⟨fork, advanced⟩) quiet upgraded,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro member contained; rw [validators] at contained; exact keys member contained
  · rw [dep']; exact emptyDep
  · rw [con']; exact emptyCon
  · rw [validators]; exact found
  · rw [sameEp]; exact atCap
  · rw [sameEp]; exact later
  · rw [balances, sameEp]; exact held
  · intro score member; rw [scores] at member; rw [sameEp]; exact scored score member
  · rw [slotEq]; exact slot

/-- Multi-slot induction for `TrackedElectra` before `GLOAS_FORK_EPOCH`. -/
private theorem TrackedElectra.of_advanceSlotsAcross {origin index : Nat} {validator : Validator}
    {balance : Gwei} {scoreStart limit : Nat}
    -- Premise.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- Premise.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- Premise.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- Premise.
    (funded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      capDrainOf preset config preset.MAX_EFFECTIVE_BALANCE_ELECTRA scoreStart
    -- Premise.
        (limit / preset.SLOTS_PER_EPOCH.toNat - origin) ≤ balance.toNat)
    -- Premise.
    (beforeGloasLim : limit / preset.SLOTS_PER_EPOCH.toNat < config.GLOAS_FORK_EPOCH.toNat) :
    -- Result.
    ∀ (steps : Nat) {start reached : ForkedBeaconState preset},
      TrackedElectra config origin index validator balance scoreStart start →
      start.state.slot.toNat + steps ≤ limit →
      advanceSlotsAcross config checks steps start = .ok reached →
      TrackedElectra config origin index validator balance scoreStart reached ∧
        reached.state.slot.toNat = start.state.slot.toNat + steps
  | 0, start, reached, holds, _, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨holds, rfl⟩
  | steps + 1, start, reached, holds, within, computed => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    obtain ⟨nextHolds, nextSlot⟩ := TrackedElectra.of_advanceSlotAcross aligned ejection quotients
      funded beforeGloasLim (by omega) holds nextOk
    obtain ⟨reachedHolds, reachedSlot⟩ := TrackedElectra.of_advanceSlotsAcross aligned ejection
      quotients funded beforeGloasLim steps nextHolds (by omega) rest
    exact ⟨reachedHolds, by omega⟩

/-- General quiet-run totality hypotheses for Electra and Fulu runs ending before Gloas. -/
theorem runHypotheses_of_quiet_electra_fulu {forked : ForkedBeaconState preset} {count : Nat}
    -- The run starts at Electra or Fulu.
    (electra : .pectra ≤ forked.fork)
    -- Premise.
    (beforeGloas : forked.fork < .glamsterdam)
    -- Preset effective-balance caps are aligned with the effective balance increment.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The ejection balance stays strictly below the Electra effective-balance cap.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The Altair and Bellatrix inactivity penalty quotients are positive.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- The starting state is quiet (no pending exits, slashings, or withdrawals).
    (quiet : Quiet forked.state)
    -- Every validator public key validates on G1.
    (keys : ∀ validator ∈ forked.state.validators.data,
      ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point)
    -- The pending deposit queue is empty.
    (emptyDep : (forked.state.pendingDeposits electra).data = #[])
    -- The pending consolidation queue is empty.
    (emptyCon : (forked.state.pendingConsolidations electra).data = #[])
    {index : Nat} {validator : Validator} {balance : Gwei} {scoreStart : Nat}
    -- A tracked validator sits at `index`.
    (found : forked.state.validators.data[index]? = some validator)
    -- That validator is active, compounding, and at the Electra cap.
    (atCap : AtCapElectra preset (getCurrentEpoch forked.state) validator)
    -- Its balance at `index` is `balance`.
    (held : forked.state.balances.data[index]? = some balance)
    -- Every inactivity score starts at most `scoreStart`.
    (scored : ∀ score ∈ (forked.state.inactivityScores (Nat.le_trans (by decide) electra)).data,
      score.toNat ≤ scoreStart)
    -- The run ends strictly before the Gloas fork epoch.
    (beforeGloasEnd : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat <
      config.GLOAS_FORK_EPOCH.toNat)
    -- Lookahead epochs stay within 64-bit bounds.
    (lookaheadRoom : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat +
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64 - 1)
    -- The tracked validator's balance covers the cap plus the cumulative drain bound.
    (funded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      capDrainOf preset config preset.MAX_EFFECTIVE_BALANCE_ELECTRA scoreStart
        ((forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat -
          (getCurrentEpoch forked.state).toNat) ≤ balance.toNat) :
    -- The four totality hypotheses hold across the `count`-slot run.
    SignersEarly config checks forked count ∧ DrawsAtCap config checks forked count ∧
      StatesSized config checks forked count ∧ EpochLimitBeforeAltair forked count := by
  have start : TrackedElectra config (getCurrentEpoch forked.state).toNat index validator balance
      scoreStart forked :=
    ⟨electra, beforeGloas, quiet, keys, emptyDep, emptyCon, found, atCap, Nat.le_refl _,
      ⟨balance, held, by rw [Nat.sub_self]; exact Nat.le_add_right _ _⟩,
      by rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact scored⟩
  have run : ∀ steps < count, ∀ reached,
      advanceSlotsAcross config checks steps forked = .ok reached →
      TrackedElectra config (getCurrentEpoch forked.state).toNat index validator balance
        scoreStart reached ∧ reached.state.slot.toNat = forked.state.slot.toNat + steps :=
    fun steps short _ computed => TrackedElectra.of_advanceSlotsAcross aligned ejection quotients
      funded beforeGloasEnd steps start (by omega) computed
  refine ⟨?_, ?_, ?_, fun early =>
    absurd (Nat.lt_of_le_of_lt (Nat.le_trans (by decide : Fork.altair ≤ .pectra) electra) early)
      (by decide)⟩
  · intro steps short reached computed _ _ cached cachedOk
    obtain ⟨holds, -⟩ := run steps short reached computed
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact holds.quiet.signers
  · intro steps short reached computed
    obtain ⟨holds, slot⟩ := run steps short reached computed
    refine ⟨fun last cached cachedOk => ?_, fun advanced advancedOk upgrading passes due => ?_⟩
    · obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
      have validators : cached.validators = reached.state.validators := by rw [cachedEq]
      have balances : cached.balances = reached.state.balances := by rw [cachedEq]
      have depEq : cached.pendingDeposits = reached.state.pendingDeposits := by rw [cachedEq]
      have conEq : cached.pendingConsolidations = reached.state.pendingConsolidations := by
        rw [cachedEq]
      have scores : ∀ a, (cached.inactivityScores a).data =
          (reached.state.inactivityScores a).data := by subst cachedEq; exact fun _ => rfl
      have epoch : getCurrentEpoch cached = getCurrentEpoch reached.state := by rw [cachedEq]; rfl
      obtain ⟨succ, bounded⟩ := crossing_of (limit := forked.state.slot.toNat + count)
        (by omega) last
      have epochNow := getCurrentEpoch_toNat reached.state
      have later := holds.later
      obtain ⟨left, leftHeld, leftBound⟩ := holds.held
      have fundedStep := funded_next_of (preset := preset) (config := config)
        (cap := preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
        (total := (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat -
          (getCurrentEpoch forked.state).toNat) (by omega) funded leftBound
      refine ⟨fun _ _ ready readyOk => ?_, fun _ _ ready readyOk => ?_,
        fun fulu synced syncedOk => ?_,
        fun gloas => absurd (Nat.lt_of_le_of_lt gloas holds.beforeGloas) (by decide)⟩
      · obtain ⟨keysEq, -⟩ := run_readyStages_atCap_electra holds.electra holds.beforeGloas
          aligned ejection quotients readyOk (by rw [depEq]; exact holds.emptyDep)
          (by rw [conEq]; exact holds.emptyCon) (by rw [validators]; exact holds.found)
          (by rw [epoch]; exact holds.atCap) (by rw [balances]; exact leftHeld)
          (fun score member => holds.scored score (by rw [← scores]; exact member)) fundedStep
        refine KeysValid.of_keys keysEq ?_
        intro member contained; rw [validators] at contained; exact holds.keys member contained
      · obtain ⟨_, _, _, readyFound, -⟩ := run_readyStages_atCap_electra holds.electra
          holds.beforeGloas aligned ejection quotients readyOk
          (by rw [depEq]; exact holds.emptyDep) (by rw [conEq]; exact holds.emptyCon)
          (by rw [validators]; exact holds.found) (by rw [epoch]; exact holds.atCap)
          (by rw [balances]; exact leftHeld)
          (fun score member => holds.scored score (by rw [← scores]; exact member)) fundedStep
        refine ⟨validator, Array.mem_of_getElem? readyFound, ?_, ?_⟩
        · have next : (getCurrentEpoch reached.state + 1).toNat =
              (getCurrentEpoch reached.state).toNat + 1 := by
            rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]; omega
          have active := UInt64.le_iff_toNat_le.mp holds.atCap.active
          simp only [isActiveValidator, holds.atCap.staying, Bool.and_eq_true, decide_eq_true_eq,
            UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, epoch, next]
          refine ⟨by omega, ?_⟩
          rw [show FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 from rfl]; omega
        · rw [holds.atCap.capped]
          simp only [drawCap, holds.electra, ↓reduceIte]
      · rw [EpochTrace.run, List.foldlM_append, bind_ok_iff] at syncedOk
        obtain ⟨ready, readyOk, tailOk⟩ := syncedOk
        simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure,
          Except.ok.injEq] at tailOk
        obtain ⟨_, eSync, rfl⟩ := tailOk
        obtain ⟨_, _, _, readyFound, -⟩ := run_readyStages_atCap_electra holds.electra
          holds.beforeGloas aligned ejection quotients readyOk
          (by rw [depEq]; exact holds.emptyDep) (by rw [conEq]; exact holds.emptyCon)
          (by rw [validators]; exact holds.found) (by rw [epoch]; exact holds.atCap)
          (by rw [balances]; exact leftHeld)
          (fun score member => holds.scored score (by rw [← scores]; exact member)) fundedStep
        have sameSync := sameQueues_action holds.electra holds.beforeGloas (by simp) eSync
        refine ⟨validator, Array.mem_of_getElem? (by rw [sameSync.1]; exact readyFound), ?_,
          fun _ => holds.atCap.unslashed, ?_⟩
        · have next : (getCurrentEpoch reached.state + preset.MIN_SEED_LOOKAHEAD + 1).toNat =
              (getCurrentEpoch reached.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by
            rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          have active := UInt64.le_iff_toNat_le.mp holds.atCap.active
          simp only [isActiveValidator, holds.atCap.staying, Bool.and_eq_true, decide_eq_true_eq,
            UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, epoch, next]
          refine ⟨by omega, ?_⟩
          rw [show FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 from rfl]; omega
        · rw [holds.atCap.capped]
          simp only [drawCap, holds.electra, ↓reduceIte]
    · have advHolds := TrackedElectra.of_advanceSlot aligned ejection quotients funded
        (by omega) holds advancedOk
      have advSlot := advanceSlot_slot advancedOk
      exact upgradesPass_electra_fulu passes advHolds.electra advHolds.beforeGloas
        (Nat.lt_of_le_of_lt (Nat.div_le_div_right (by dsimp only; omega)) beforeGloasEnd)
        (by
          dsimp only
          have hdiv := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
            (show advanced.slot.toNat ≤ forked.state.slot.toNat + count by omega)
          omega)
        advHolds.found advHolds.atCap due
  · intro steps short reached computed gloas
    obtain ⟨holds, -⟩ := run steps short reached computed
    exact absurd (Nat.lt_of_le_of_lt gloas holds.beforeGloas) (by decide)


end EthLib.Consensus
