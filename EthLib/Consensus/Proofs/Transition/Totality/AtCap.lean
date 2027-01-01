module

public import EthLib.Consensus.Proofs.Transition.Totality.EpochElectra
public import EthLib.Consensus.Proofs.Transition.Totality.Rewards
import EthLib.Base.Proofs.Nat
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.RegistryOutcomes
import Batteries.Data.UInt

/-!
# Proofs: a validator at the cap stays there through an epoch before Gloas

Before Electra an epoch adds no validator and changes no key.

From Altair, a validator at the cap loses at most one base reward and its inactivity penalty.

If it starts at least that much above the cap, its record is the same after the epoch.

From Electra the cap is that of compounding credentials.

There, the queues of pending deposits and consolidations must also be empty.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 EpochStage EpochTrace

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state ready after : BeaconState preset fork}

/-- From Altair, a bound on what an epoch's rewards take from a validator at or below a cap.

The score is a bound on its inactivity score after the update. -/
def Preset.capPenalty (preset : Preset) (config : Config) (cap : Gwei) (score : Nat) : Nat :=
  -- The missed source and target cost at most one base reward, at a total of one increment.
  cap.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt) +
    -- The inactivity penalty adds the cap times the score, over the bias times a quotient.
    --
    -- That quotient is the smaller of those of Altair and Bellatrix.
    cap.toNat * score /
      (config.INACTIVITY_SCORE_BIAS.toNat * min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
        preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)

/-- A validator at the cap before Electra, active at an epoch and every epoch after it.

It is unslashed, has joined the activation queue, and is active from that epoch.

It has no exit set, so it stays active, and its effective balance is the cap before Electra. -/
structure AtCap (preset : Preset) (epoch : Epoch) (validator : Validator) : Prop where
  /-- The validator is not slashed. -/
  unslashed : validator.slashed = false
  /-- The validator has joined the activation queue. -/
  queued : validator.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH
  /-- The validator is activated at that epoch or before. -/
  active : validator.activationEpoch ≤ epoch
  /-- The validator has no exit set. -/
  staying : validator.exitEpoch = FAR_FUTURE_EPOCH
  /-- The effective balance is the cap before Electra. -/
  capped : validator.effectiveBalance = preset.MAX_EFFECTIVE_BALANCE

/-! ## The keys -/

/-- Before Electra, one stage of an epoch keeps the keys as a prefix and adds no validator. -/
private theorem keys_action (before : fork < .pectra) {stage : EpochStage}
    {s t : BeaconState preset fork} (computed : action config checks stage s = .ok t) :
    validatorKeys s <+: validatorKeys t ∧ t.validators.data.size ≤ s.validators.data.size := by
  by_cases ordinary : stage ≠ .justification ∧ stage ≠ .payments ∧ stage ≠ .participation ∧
      stage ≠ .pendingDeposits
  · exact ⟨(mutatorEpochFrameLaws.toEpochStepLaws.epochEdge ordinary computed).pubkeysPrefix,
      Nat.le_of_eq (loadKeptLaws.epochEdge ordinary computed).1⟩
  have notElectra : ¬ Fork.pectra ≤ fork := Nat.not_le_of_lt before
  have notGloas : ¬ Fork.glamsterdam ≤ fork := fun h => notElectra (Nat.le_trans (by decide) h)
  have edge := action_cases.mp computed
  have same (kept : t.validators = s.validators) :
      validatorKeys s <+: validatorKeys t ∧ t.validators.data.size ≤ s.validators.data.size := by
    rw [validatorKeys, validatorKeys, kept]
    exact ⟨List.prefix_refl _, Nat.le_refl _⟩
  cases stage <;> simp only [ne_eq, not_and, Decidable.not_not, reduceCtorEq,
    imp_false, not_true_eq_false] at ordinary <;> simp only [Edge] at edge
  case justification => exact same (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1
  case pendingDeposits =>
    simp only [notElectra, ↓reduceDIte] at edge
    exact same (by rw [edge])
  case payments =>
    simp only [notGloas, ↓reduceDIte] at edge
    exact same (by rw [edge])
  case participation =>
    split at edge
    · exact same (by rw [← edge]; rfl)
    · exact ⟨(mutatorEpochFrameLaws.processParticipationRecordUpdates edge).pubkeysPrefix,
        Nat.le_of_eq (loadKeptLaws.processParticipationRecordUpdates edge).1⟩

/-- Before Electra, the stages before the sync committee update keep the keys of the registry. -/
theorem run_readyStages_validatorKeys (before : fork < .pectra)
    (computed : run (action config checks) readyStages state = .ok ready) :
    validatorKeys ready = validatorKeys state := by
  have kept := (run_ok_iff.mp computed).transport
    (fun s t => validatorKeys s <+: validatorKeys t ∧
      t.validators.data.size ≤ s.validators.data.size)
    (fun _ => ⟨List.prefix_refl _, Nat.le_refl _⟩)
    (fun one two => ⟨one.1.trans two.1, Nat.le_trans two.2 one.2⟩)
    (fun _ _ _ _ ok => keys_action before ok)
  exact (kept.1.eq_of_length_le (by simpa [validatorKeys] using kept.2)).symm

/-- Before Electra, the epoch transition keeps the keys of the registry. -/
theorem processEpoch_validatorKeys (before : fork < .pectra)
    (computed : processEpoch config checks state = .ok after) :
    validatorKeys after = validatorKeys state := by
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  have same : validatorKeys justified = validatorKeys state := by
    unfold validatorKeys
    rw [(processJustificationAndFinalization_keeps justifiedOk).2.2.2.2.2.1]
  have kept := frame.pubkeysPrefix
  rw [same] at kept
  -- Before Electra the load is the size of the registry, which the epoch never raises.
  have load := processEpoch_registryLoad_le computed
  have notElectra : ¬ Fork.pectra ≤ fork := Nat.not_le_of_lt before
  simp only [registryLoad, notElectra, ↓reduceDIte, Nat.add_zero] at load
  exact (kept.eq_of_length_le (by simpa [validatorKeys] using load)).symm

/-! ## The validator at the cap -/

/-- Two states with the same registry, balances, slot and pending queues. -/
private def Same (s t : BeaconState preset fork) : Prop :=
  t.validators = s.validators ∧ t.balances = s.balances ∧ t.slot = s.slot ∧
    t.pendingDeposits = s.pendingDeposits ∧ t.pendingConsolidations = s.pendingConsolidations

/-- From Altair before Gloas, nine stages keep the registry, the balances, the slot and the queues.

Before Electra, the two stages of the pending queues keep them too. -/
private theorem same_action (altair : .altair ≤ fork) (beforeGloas : fork < .glamsterdam)
    {stage : EpochStage} (member : stage ∈ [.eth1Reset, .payments, .slashingsReset, .randaoReset,
      .history, .participation, .syncCommittees, .proposerLookahead, .ptcWindow] ∨
      fork < .pectra ∧ stage ∈ [.pendingDeposits, .pendingConsolidations])
    {s t : BeaconState preset fork} (computed : action config checks stage s = .ok t) :
    Same s t := by
  have notGloas : ¬ Fork.glamsterdam ≤ fork := Nat.not_le_of_lt beforeGloas
  have edge := action_cases.mp computed
  cases stage <;> simp only [Edge] at edge <;> try (simp at member; done)
  case eth1Reset =>
    have before : fork < Fork.heze := Nat.lt_trans beforeGloas (by decide)
    simp only [before, ↓reduceDIte] at edge
    rw [processEth1DataReset_frame edge]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case pendingDeposits | pendingConsolidations =>
    have notElectra : ¬ Fork.pectra ≤ fork := by
      simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or,
        and_true] at member
      exact Nat.not_le_of_lt member
    simp only [notElectra, ↓reduceDIte] at edge
    subst edge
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
    split at edge
    · rw [processHistoricalSummariesUpdate_frame edge]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [processHistoricalRootsUpdate_frame edge]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case participation =>
    simp only [altair, ↓reduceDIte] at edge
    subst edge
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case syncCommittees =>
    simp only [altair, ↓reduceDIte] at edge
    unfold processSyncCommitteeUpdates at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case proposerLookahead =>
    split at edge
    · rw [processProposerLookahead_frame edge]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case ptcWindow =>
    simp only [notGloas, ↓reduceDIte] at edge
    subst edge
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A fold of the balance through some deltas loses at most the sum of the penalties. -/
private theorem foldlM_penalties_le {i : Nat} :
    ∀ (deltas : List RewardsAndPenalties) (start result : Gwei),
      deltas.foldlM (fun balance delta => (addChecked balance (delta.rewards.getD i 0)).map
          fun raised => saturatingSub raised (delta.penalties.getD i 0)) start = .ok result →
        start.toNat ≤ result.toNat + (deltas.map fun delta =>
            (delta.penalties.getD i 0).toNat).sum := by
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

/-- From Altair, a base reward is at most that of a cap at or above it, at one increment. -/
private theorem baseReward_le
    -- The fork is Altair or later, and a state.
    (altair : .altair ≤ fork) {s : BeaconState preset fork}
    -- The total active balance of `s` is `total`, and a base reward `base` and a position `i`.
    {total base : Gwei} (totalOk : getTotalActiveBalance s = .ok total) {i : Nat}
    -- The position `i` holds `validator`.
    {validator : Validator} (found : s.validators.data[i]? = some validator)
    -- The registry is within its limit.
    (within : s.RegistryWithinLimit)
    -- The effective balance of the validator is at most a cap.
    {cap : Gwei} (atMost : validator.effectiveBalance ≤ cap)
    -- The base reward of the validator at that total is `base`.
    (baseOk : getBaseReward s total i.toUInt64 = .ok base) :
    -- The reward is at most that of the cap at a total of one increment.
    base.toNat ≤ cap.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt) := by
  -- The total is at least one increment, and a larger total gives a smaller reward.
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have read := getValidator_toUInt64 within.indexable inside
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
  rw [found] at read
  simp only [getBaseReward, bind_ok_iff, read, altair, ↓reduceIte, liftArith, mapError_ok_iff,
    divChecked_ok_iff_div_eq, Except.ok.injEq, exists_eq_left'] at baseOk
  obtain ⟨_, ⟨-, rfl⟩, per, perOk, multiplied⟩ := baseOk
  simp only [getBaseRewardPerIncrement, liftArith, mapError_ok_iff, bind_ok_iff] at perOk
  obtain ⟨product, productOk, divided⟩ := perOk
  have low := UInt64.le_iff_toNat_le.mp
    (le_getTotalBalance (getTotalActiveBalance_ok totalOk))
  rw [(mulChecked_ok_iff.mp multiplied).2, UInt64.toNat_div]
  rw [divChecked_ok_iff, toNat_integerSquareroot] at divided
  rw [(mulChecked_ok_iff.mp productOk).2] at divided
  rw [divided.2]
  -- A total of at least one increment has a root of at least that of one increment.
  rcases Nat.eq_zero_or_pos preset.EFFECTIVE_BALANCE_INCREMENT.toNat with zero | positive
  · simp [zero]
  · exact Nat.mul_le_mul (Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp atMost))
      (Nat.div_le_div_left (Nat.sqrt_le_sqrt low) (Nat.sqrt_pos.mpr positive))

/-- From Altair, a flag takes from a validator at most its weight of the base reward of a cap. -/
private theorem flagPenalty_le
    -- The fork is Altair or later, and a state.
    (altair : .altair ≤ fork) {s : BeaconState preset fork}
    -- The registry is within its limit, and a flag index.
    (within : s.RegistryWithinLimit) {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    -- The rewards and the penalties of the flag.
    {rewards penalties : Array Gwei}
    -- The deltas of the flag are `rewards` and `penalties`, and a position `i`.
    (computed : getFlagIndexDeltas s altair flagIndex = .ok { rewards, penalties }) {i : Nat}
    -- The position `i` holds `validator`.
    {validator : Validator} (found : s.validators.data[i]? = some validator)
    -- The effective balance of the validator is at most a cap.
    {cap : Gwei} (atMost : validator.effectiveBalance ≤ cap) :
    -- Its penalty is at most the weight of the flag, over the denominator, of a base reward.
    (penalties.getD i 0).toNat ≤
      -- That base reward is the one of the cap at a total of one increment.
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
  have bounded := baseReward_le altair totalOk found within atMost baseOk
  by_cases member : i.toUInt64 ∈ participating
  · obtain ⟨_, _, _, zero⟩ := set member
    rw [zero]
    exact Nat.zero_le _
  · rw [(unset member).2]
    split
    · exact Nat.zero_le _
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ bounded)

/-- From Altair, the inactivity penalty of a validator is at most that of a cap and a bound. -/
private theorem inactivityPenalty_le
    -- The fork is Altair or later, and a state.
    (altair : .altair ≤ fork) {s : BeaconState preset fork}
    -- The registry is within its limit.
    (within : s.RegistryWithinLimit)
    -- The inactivity penalty quotients of Altair and Bellatrix are positive.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- The rewards and the penalties of inactivity.
    {rewards penalties : Array Gwei}
    -- The inactivity deltas are `rewards` and `penalties`, and a position `i`.
    (computed : getInactivityPenaltyDeltas config s = .ok { rewards, penalties }) {i : Nat}
    -- The position `i` holds `validator`.
    {validator : Validator} (found : s.validators.data[i]? = some validator)
    -- The effective balance of the validator is at most a cap, and a bound `bound`.
    {cap : Gwei} (atMost : validator.effectiveBalance ≤ cap) {bound : Nat}
    -- The bound is at least every inactivity score.
    (scored : ∀ score ∈ (s.inactivityScores altair).data, score.toNat ≤ bound) :
    -- The penalty is at most cap * bound / (bias * the lesser of the two quotients).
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
    -- From Altair the quotient of the fork is one of the two, so at least the least of them.
    have least : min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
        preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat ≤
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat := by
      simp only [parameters, ge_iff_le]
      split
      · exact Nat.min_le_right _ _
      · exact Nat.min_le_left _ _
    rcases Nat.eq_zero_or_pos config.INACTIVITY_SCORE_BIAS.toNat with zero | biased
    · simp [zero]
    · exact Nat.div_le_div (Nat.mul_le_mul (UInt64.le_iff_toNat_le.mp atMost) low)
        (Nat.mul_le_mul_left _ least)
        (Nat.ne_of_gt (Nat.mul_pos biased quotients))
  · rw [exempt (by cases eligible <;> simp_all)]
    exact Nat.zero_le _

/-- From Altair before Gloas, the rewards take at most one cap penalty from a validator. -/
private theorem rewards_atCap
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    -- The inactivity penalty quotients of Altair and Bellatrix are positive.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- The rewards and penalties take `s` to `t`.
    {s t : BeaconState preset fork} (computed : processRewardsAndPenalties config s = .ok t)
    -- A position `i`, its validator and balance, and a bound `bound`.
    {i : Nat} {validator : Validator} {balance : Gwei} {bound : Nat}
    -- The position `i` holds `validator`.
    (found : s.validators.data[i]? = some validator)
    -- The effective balance of the validator is at most a cap.
    {cap : Gwei} (atMost : validator.effectiveBalance ≤ cap)
    -- Its balance is `balance`.
    (held : s.balances.data[i]? = some balance)
    -- The bound is at least every inactivity score.
    (scored : ∀ score ∈ (s.inactivityScores altair).data, score.toNat ≤ bound) :
    -- The position `i` holds a balance `left` after.
    ∃ left, t.balances.data[i]? = some left ∧
      -- The balance falls by at most the penalty at the cap for that bound.
      balance.toNat ≤ left.toNat + preset.capPenalty config cap bound := by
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
  have bounded0 := flagPenalty_le altair within d0 found atMost
  have bounded1 := flagPenalty_le altair within d1 found atMost
  have bounded2 := flagPenalty_le altair within d2 found atMost
  have inactive := inactivityPenalty_le altair within quotients penalized found atMost scored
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
  -- The three flags take at most 54 of 64 parts of one base reward.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
  unfold Preset.capPenalty
  generalize cap.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
    (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt) = base at *
  omega

/-- Before Electra, the registry updates keep the record of a validator at the cap.

The ejection balance must be below the cap, and the current epoch below the last one. -/
private theorem registry_atCap (before : fork < .pectra)
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE)
    {s t : BeaconState preset fork} (computed : processRegistryUpdates config s = .ok t)
    {i : Nat} {validator : Validator} (found : s.validators.data[i]? = some validator)
    (atCap : AtCap preset (getCurrentEpoch s) validator)
    (small : (getCurrentEpoch s).toNat + 1 < 2 ^ 64) :
    t.validators.data[i]? = some validator := by
  have notGloas : fork < .glamsterdam := Nat.lt_trans before (by decide)
  -- A write at another position keeps the validator at this one.
  have other {b : BeaconState preset fork} {j : Nat} (inside : j < b.validators.data.size)
      (v : Validator) (different : j ≠ i) :
      (b.putValidator j inside v).validators.data[i]? = b.validators.data[i]? := by
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    exact Array.getElem?_set_ne inside different
  obtain ⟨updated, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra before computed
  -- The first pass neither queues nor ejects the validator, and leaves it as it is.
  have first : updated.validators.data[i]? = some validator := by
    refine foldlM_ok_invariant (fun b : BeaconState preset fork =>
      b.validators.data[i]? = some validator) (fun b j b' kept ok => ?_) found updatedOk
    simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨read, readOk, queued, queuedOk, marked, markedOk, ok⟩ := ok
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok markedOk
    by_cases same : j = i
    · subst same
      simp only [getValidatorAt, kept, Except.ok.injEq] at readOk
      subst readOk
      have notQueued : isEligibleForActivationQueue preset fork validator = false := by
        simp [isEligibleForActivationQueue, atCap.queued]
      simp only [queueForActivation, notQueued, Bool.false_eq_true, ↓reduceIte, pure,
        Except.pure, Except.ok.injEq] at queuedOk
      subst queuedOk
      have notLow : ¬ validator.effectiveBalance ≤ config.EJECTION_BALANCE := by
        rw [atCap.capped]
        exact UInt64.not_le.mpr ejection
      simp only [notLow, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure,
        Except.pure, Except.ok.injEq] at ok
      subst ok
      simp [BeaconState.putValidator]
    · split at ok
      · simp only [bind_ok_iff, liftAccessor_ok] at ok
        obtain ⟨position, positionOk, exited⟩ := ok
        have named := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp positionOk)).2
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok exited
        · rw [other inside _ same]
          exact kept
        · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
          obtain ⟨inside', rfl⟩ := setValidator_ok set
          rw [other inside' _ (named ▸ same)]
          change (b.putValidator j inside queued).validators.data[i]? = _
          rw [other inside _ same]
          exact kept
      · simp only [pure, Except.pure, Except.ok.injEq] at ok
        subst ok
        rw [other inside _ same]
        exact kept
  -- The validator was activated by the current epoch, so it is not in the activation queue.
  refine foldlM_ok_invariant_of_mem (fun b : BeaconState preset fork =>
    b.validators.data[i]? = some validator) (fun b index b' member kept ok => ?_) first activated
  obtain ⟨position, queued, named, located, eligible⟩ :=
    mem_activationQueue (List.mem_of_mem_take member)
  have apart : position ≠ i := by
    rintro rfl
    rw [first, Option.some.injEq] at located
    subst located
    have far := activationEpoch_of_isEligibleForActivation eligible
    have active := UInt64.le_iff_toNat_le.mp atCap.active
    rw [far] at active
    have last : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    omega
  have small : index.toNat = position := by
    rw [← named]
    exact toNat_toUInt64_of_lt (updated.registryWithinLimit_of_lt notGloas)
      (Array.getElem?_eq_some_iff.mp located).1
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, _, _, _, set⟩ := ok
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  rw [other inside _ (small ▸ apart)]
  exact kept

/-- Before Gloas, the slashings keep the balance of an unslashed validator. -/
private theorem slashings_atCap (beforeGloas : fork < .glamsterdam)
    {s t : BeaconState preset fork} (computed : processSlashings s = .ok t) {i : Nat}
    {validator : Validator} (found : s.validators.data[i]? = some validator)
    (unslashed : validator.slashed = false) :
    t.balances.data[i]? = s.balances.data[i]? := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have notDue : ¬ SlashingPenaltyDue preset (getCurrentEpoch s) validator := by
    simp [SlashingPenaltyDue, unslashed]
  -- Electra changes the penalty, but neither form charges an unslashed validator.
  by_cases electra : .pectra ≤ fork
  all_goals first
    | obtain ⟨_, _, _, _, each⟩ := processSlashings_balances_of_electra electra
        (s.registryWithinLimit_of_lt beforeGloas).indexable computed
    | obtain ⟨_, _, _, _, each⟩ :=
        processSlashings_balances_of_lt_electra (Nat.lt_of_not_le electra) computed
  all_goals
    obtain ⟨other, otherFound, lowered⟩ := (each i).1 inside
    rw [found, Option.some.injEq] at otherFound
    subst otherFound
    rw [lowered]
    simp only [notDue, ↓reduceIte]
    cases s.balances.data[i]? <;> rfl

/-- The effective balance updates keep a validator at its cap while its balance is at least it. -/
private theorem effective_atCap
    -- The effective balance updates take `s` to `t`.
    {s t : BeaconState preset fork} (computed : processEffectiveBalanceUpdates s = .ok t)
    -- A position `i`, its validator, its balance and a cap.
    {i : Nat} {validator : Validator} {balance cap : Gwei}
    -- The position `i` holds `validator`.
    (found : s.validators.data[i]? = some validator)
    -- The cap is the largest effective balance of the validator at the fork.
    (largest : maxEffectiveBalanceAtFork preset fork validator = cap)
    -- The cap is a whole number of increments.
    (whole : cap.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The effective balance of the validator is the cap.
    (capped : validator.effectiveBalance = cap)
    -- Its balance is `balance`.
    (held : s.balances.data[i]? = some balance)
    -- The balance is at least the cap.
    (high : cap.toNat ≤ balance.toNat) :
    -- The record at the position stays.
    t.validators.data[i]? = some validator := by
  obtain ⟨effectiveBalance, updated, scalar⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq computed found held
  rw [largest] at scalar
  rw [updated]
  -- A balance at least the cap rounds down to at least the cap, since the cap is aligned.
  have rounded : cap ≤ balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT := by
    rw [UInt64.le_iff_toNat_le, Base.Uint64.toNat_sub_mod]
    simpa only [whole, Nat.sub_zero] using
      Base.rounded_mono preset.EFFECTIVE_BALANCE_INCREMENT.toNat high
  -- So the update keeps the effective balance, or gives the cap, which is the effective balance.
  have same : effectiveBalance = validator.effectiveBalance := by
    rcases updatedEffectiveBalance_cases scalar with kept | rfl
    · exact kept
    · rw [capped]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_min]
      exact Nat.min_eq_right (UInt64.le_iff_toNat_le.mp rounded)
  rw [same]

/-- From Altair before Electra, a validator at the cap keeps its record before the sync update. -/
theorem run_readyStages_atCap
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The two caps and the least activation balance of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The cap must be above the ejection balance.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE)
    -- The inactivity penalty quotients of Altair and Bellatrix must be positive.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- The stages of the epoch before the sync committee update take `state` to `ready`.
    (computed : run (action config checks) readyStages state = .ok ready)
    -- A position, its validator and balance, and a bound on the scores.
    {index : Nat} {validator : Validator} {balance : Gwei} {bound : Nat}
    -- The position holds `validator`.
    (found : state.validators.data[index]? = some validator)
    -- The validator is unslashed, queued and active, with no exit and the cap as effective balance.
    (atCap : AtCap preset (getCurrentEpoch state) validator)
    -- Its balance is `balance`.
    (held : state.balances.data[index]? = some balance)
    -- Every inactivity score is at most the bound.
    (scored : ∀ score ∈ (state.inactivityScores altair).data, score.toNat ≤ bound)
    -- The balance is at least the cap plus the penalty at the bound plus the score bias.
    (funded : preset.MAX_EFFECTIVE_BALANCE.toNat +
      preset.capPenalty config preset.MAX_EFFECTIVE_BALANCE
        (bound + config.INACTIVITY_SCORE_BIAS.toNat) ≤ balance.toNat) :
    -- The record at the position stays.
    ready.validators.data[index]? = some validator ∧
      -- The position holds a balance `left` after.
      ∃ left, ready.balances.data[index]? = some left ∧
        -- The balance loses at most that penalty.
        balance.toNat ≤
          left.toNat + preset.capPenalty config preset.MAX_EFFECTIVE_BALANCE
            (bound + config.INACTIVITY_SCORE_BIAS.toNat) := by
  have beforeGloas : fork < .glamsterdam := Nat.lt_trans before (by decide)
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
  -- Justification and the scores keep the registry, the balances and the slot.
  have j1 := processJustificationAndFinalization_eq (action_cases.mp e1)
  have v1 : s1.validators = state.validators := by rw [j1]
  have b1 : s1.balances = state.balances := by rw [j1]
  have t1 : s1.slot = state.slot := by rw [j1]
  have scores1 : s1.inactivityScores = state.inactivityScores := by rw [j1]
  have i2 : processInactivityUpdates config s1 altair = .ok s2 := by
    simpa only [Edge, altair, ↓reduceDIte] using action_cases.mp e2
  have f2 := processInactivityUpdates_frame i2
  have v2 : s2.validators = s1.validators := by rw [f2]
  have b2 : s2.balances = s1.balances := by rw [f2]
  have t2 : s2.slot = s1.slot := by rw [f2]
  have scored2 := processInactivityUpdates_scoreBound i2 (by rw [scores1]; exact scored)
  -- The rewards take at most one penalty.
  have r3 : processRewardsAndPenalties config s2 = .ok s3 := action_cases.mp e3
  have f3 := processRewardsAndPenalties_frame r3
  have v3 : s3.validators = s2.validators := by rw [f3]
  have t3 : s3.slot = s2.slot := by rw [f3]
  have found2 : s2.validators.data[index]? = some validator := by rw [v2, v1]; exact found
  have held2 : s2.balances.data[index]? = some balance := by rw [b2, b1]; exact held
  obtain ⟨left, held3, lost⟩ :=
    rewards_atCap altair beforeGloas quotients r3
      found2 (by rw [atCap.capped]; exact UInt64.le_refl _) held2 scored2
  have found3 : s3.validators.data[index]? = some validator := by rw [v3]; exact found2
  -- The later stages keep the slot, so the epoch is below the last one.
  have r4 : processRegistryUpdates config s3 = .ok s4 := action_cases.mp e4
  obtain ⟨t4, b4, -⟩ := processRegistryUpdates_registryKept before r4
  have r5 : processSlashings s4 = .ok s5 := action_cases.mp e5
  have f5 := processSlashings_frame r5
  have v5 : s5.validators = s4.validators := by rw [f5]
  have t5 : s5.slot = s4.slot := by rw [f5]
  have same6 := same_action altair beforeGloas (by simp [before]) e6
  have same7 := same_action altair beforeGloas (by simp [before]) e7
  have same8 := same_action altair beforeGloas (by simp [before]) e8
  have same9 := same_action altair beforeGloas (by simp) e9
  have r10 : processEffectiveBalanceUpdates s9 = .ok s10 := action_cases.mp e10
  have f10 := processEffectiveBalanceUpdates_frame r10
  have b10 : s10.balances = s9.balances := by rw [f10]
  have t10 : s10.slot = s9.slot := by rw [f10]
  obtain ⟨next, -, nextEq, -, -⟩ := processSlashingsReset_eq (action_cases.mp e11)
  have epoch3 : getCurrentEpoch s3 = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [t3, t2, t1]
  have epoch10 : getCurrentEpoch s10 = getCurrentEpoch s3 := by
    unfold getCurrentEpoch
    rw [t10, same9.2.2.1, same8.2.2.1, same7.2.2.1, same6.2.2.1, t5, t4]
  have small : (getCurrentEpoch s3).toNat + 1 < 2 ^ 64 := by
    rw [← epoch10, ← nextEq]
    exact next.toNat_lt
  -- The registry, the slashings and the effective balances keep the validator.
  have found4 := registry_atCap before ejection r4 found3 (epoch3 ▸ atCap) small
  have held5 : s5.balances.data[index]? = some left := by
    rw [slashings_atCap beforeGloas r5 found4 atCap.unslashed, b4]
    exact held3
  have found9 : s9.validators.data[index]? = some validator := by
    rw [same9.1, same8.1, same7.1, same6.1, v5]
    exact found4
  have held9 : s9.balances.data[index]? = some left := by
    rw [same9.2.1, same8.2.1, same7.2.1, same6.2.1]
    exact held5
  have high : preset.MAX_EFFECTIVE_BALANCE.toNat ≤ left.toNat := by omega
  -- Before Electra, the largest effective balance of every validator is the cap.
  have notElectra : ¬ Fork.pectra ≤ fork := Nat.not_le_of_lt before
  have whole :
      preset.MAX_EFFECTIVE_BALANCE.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
    have := congrArg UInt64.toNat aligned.1
    rwa [UInt64.toNat_mod] at this
  have found10 := effective_atCap r10 found9
    (by simp only [maxEffectiveBalanceAtFork, notElectra, ↓reduceIte]) whole
    atCap.capped held9 high
  have same11 := same_action altair beforeGloas (by simp) e11
  have same12 := same_action altair beforeGloas (by simp) e12
  have same13 := same_action altair beforeGloas (by simp) e13
  have same14 := same_action altair beforeGloas (by simp) e14
  refine ⟨?_, left, ?_, lost⟩
  · rw [same14.1, same13.1, same12.1, same11.1]
    exact found10
  · rw [same14.2.1, same13.2.1, same12.2.1, same11.2.1, b10]
    exact held9

/-- From Altair before Electra, a validator at the cap keeps its record through the epoch. -/
theorem processEpoch_atCap
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The two caps and the least activation balance of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The cap must be above the ejection balance.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE)
    -- The inactivity penalty quotients of Altair and Bellatrix must be positive.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- The epoch processing takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after)
    -- A position, its validator and balance, and a bound on the scores.
    {index : Nat} {validator : Validator} {balance : Gwei} {bound : Nat}
    -- The position holds `validator`.
    (found : state.validators.data[index]? = some validator)
    -- The validator is unslashed, queued and active, with no exit and the cap as effective balance.
    (atCap : AtCap preset (getCurrentEpoch state) validator)
    -- Its balance is `balance`.
    (held : state.balances.data[index]? = some balance)
    -- Every inactivity score is at most the bound.
    (scored : ∀ score ∈ (state.inactivityScores altair).data, score.toNat ≤ bound)
    -- The balance is at least the cap plus the penalty at the bound plus the score bias.
    (funded : preset.MAX_EFFECTIVE_BALANCE.toNat +
      preset.capPenalty config preset.MAX_EFFECTIVE_BALANCE
        (bound + config.INACTIVITY_SCORE_BIAS.toNat) ≤ balance.toNat) :
    -- The record at the position stays.
    after.validators.data[index]? = some validator ∧
      -- The position holds a balance `left` after.
      ∃ left, after.balances.data[index]? = some left ∧
        -- The balance loses at most that penalty.
        balance.toNat ≤
          left.toNat + preset.capPenalty config preset.MAX_EFFECTIVE_BALANCE
            (bound + config.INACTIVITY_SCORE_BIAS.toNat) := by
  obtain ⟨ready, synced, head, e1, tail⟩ := processEpoch_cut .syncCommittees computed
  obtain ⟨kept, left, held, lost⟩ := run_readyStages_atCap altair before aligned ejection
    quotients (run_ok_iff.mpr head) found atCap held scored funded
  -- The update of the sync committees keeps the registry and the balances.
  have same1 := same_action altair (Nat.lt_trans before (by decide)) (by simp) e1
  -- Before Electra, the stages after that update keep the state.
  have last := tail.eq_of_lt_startsAt (Nat.lt_trans before (by decide : Fork.pectra < .fusaka))
    (by decide)
  refine ⟨?_, left, ?_, lost⟩
  · rw [last, same1.1]
    exact kept
  · rw [last, same1.2.1]
    exact held

/-! ## From Electra -/

/-- A compounding validator at the cap from Electra, active from an epoch on.

It is unslashed, has joined the activation queue, and is active from that epoch.

It has no exit set, so it stays active, and its effective balance is the cap from Electra. -/
structure AtCapElectra (preset : Preset) (epoch : Epoch) (validator : Validator) : Prop where
  /-- The validator is not slashed. -/
  unslashed : validator.slashed = false
  /-- The validator has joined the activation queue. -/
  queued : validator.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH
  /-- The validator is activated at that epoch or before. -/
  active : validator.activationEpoch ≤ epoch
  /-- The validator has no exit set. -/
  staying : validator.exitEpoch = FAR_FUTURE_EPOCH
  /-- The validator has compounding credentials, so its cap is the one from Electra. -/
  compounding : hasCompoundingWithdrawalCredential validator = true
  /-- The effective balance is the cap from Electra. -/
  capped : validator.effectiveBalance = preset.MAX_EFFECTIVE_BALANCE_ELECTRA

/-- From Electra, the registry updates keep the record of a validator at the cap. -/
private theorem registry_atCapElectra (electra : .pectra ≤ fork)
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    {s t : BeaconState preset fork} (computed : processRegistryUpdates config s = .ok t)
    {i : Nat} {validator : Validator} (found : s.validators.data[i]? = some validator)
    (atCap : AtCapElectra preset (getCurrentEpoch s) validator) :
    t.validators.data[i]? = some validator := by
  obtain ⟨activation, activationOk, outcomes⟩ :=
    processRegistryUpdates_cases_of_electra electra computed
  obtain ⟨updated, updatedFound, outcome⟩ := outcomes i validator found
  -- The epoch of an activation fits, so the current epoch plus one is below `2^64`.
  have small : (getCurrentEpoch s).toNat + 1 < 2 ^ 64 := by
    unfold computeActivationExitEpoch at activationOk
    simp only [bind_ok_iff] at activationOk
    obtain ⟨next, nextOk, -⟩ := activationOk
    have fits := (addChecked_ok_iff.mp nextOk).1
    rwa [UInt64.toNat_one] at fits
  have notQueued : isEligibleForActivationQueue preset fork validator = false := by
    simp [isEligibleForActivationQueue, atCap.queued]
  have notLow : ¬ validator.effectiveBalance ≤ config.EJECTION_BALANCE := by
    rw [atCap.capped]
    exact UInt64.not_le.mpr ejection
  -- It neither joins the queue nor is ejected, and it was activated, so it stays.
  rcases outcome with ⟨queued, -⟩ | ⟨-, -, low, -⟩ | ⟨-, -, low, -⟩ | ⟨-, -, eligible, -⟩ |
    ⟨-, -, -, rfl⟩
  · rw [notQueued] at queued
    cases queued
  · exact absurd low notLow
  · exact absurd low notLow
  · have far := activationEpoch_of_isEligibleForActivation eligible
    have active := UInt64.le_iff_toNat_le.mp atCap.active
    rw [far] at active
    have last : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    omega
  · exact updatedFound

/-- A pass of the pending deposits over an empty list keeps the state and processes nothing. -/
private theorem passPendingDeposits_of_nil
    -- The inputs of the pass: its stop test, epoch, churn, state, counts and postponed deposits.
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei}
    {s : BeaconState preset fork} {processed : Gwei} {count : Nat}
    {postponed : Array PendingDeposit}
    -- The list of deposits is empty.
    {deposits : List PendingDeposit} (empty : deposits = [])
    -- The result of the pass.
    {pass : { pass : PendingDepositsPass preset fork //
      pass.rest.length + pass.postponed.size ≤ deposits.length + postponed.size }}
    -- The pass over the list gives `pass`.
    (computed : passPendingDeposits config checks stop nextEpoch available s processed count
      postponed deposits = .ok pass) :
    -- The pass keeps the state, leaves nothing and reaches no churn limit.
    pass.val = { state := s, rest := [], postponed, processed, churnReached := false } := by
  subst empty
  simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at computed
  exact (congrArg Subtype.val computed).symm

/-- From Electra, the pending deposits of an empty queue keep the registry and the balances. -/
private theorem pendingDeposits_of_empty (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork}
    (computed : processPendingDeposits config checks s electra = .ok t)
    (empty : (s.pendingDeposits electra).data = #[]) :
    t.validators = s.validators ∧ t.balances = s.balances ∧
      (t.pendingDeposits electra).data = #[] ∧
      t.pendingConsolidations = s.pendingConsolidations := by
  simp only [processPendingDeposits, bind_ok_iff] at computed
  obtain ⟨_, _, _, _, _, _, _, _, ⟨pass, _⟩, passed, rest⟩ := computed
  have kept : pass = ⟨s, [], #[], 0, false⟩ := passPendingDeposits_of_nil (by simp [empty]) passed
  subst kept
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at rest
  obtain ⟨_, rfl, rfl⟩ := rest
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- From Electra, the pending consolidations of an empty queue keep the registry and balances. -/
private theorem pendingConsolidations_of_empty (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} (computed : processPendingConsolidations s electra = .ok t)
    (empty : (s.pendingConsolidations electra).data = #[]) :
    t.validators = s.validators ∧ t.balances = s.balances ∧
      t.pendingDeposits = s.pendingDeposits ∧ (t.pendingConsolidations electra).data = #[] := by
  simp only [processPendingConsolidations, bind_ok_iff] at computed
  obtain ⟨_, _, pair, passed, rest⟩ := computed
  rw [empty, Array.toList_empty] at passed
  simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at passed
  subst passed
  simp only [pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  exact ⟨rfl, rfl, rfl, by simp [empty]⟩

/-- From Electra before Gloas, a validator at the cap keeps its record before the sync update.

The queues of pending deposits and consolidations must be empty, and they stay so. -/
theorem run_readyStages_atCapElectra
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    -- The two caps and the least activation balance of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The cap from Electra must be above the ejection balance.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The inactivity penalty quotients of Altair and Bellatrix must be positive.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- The stages of the epoch before the sync committee update take `state` to `ready`.
    (computed : run (action config checks) readyStages state = .ok ready)
    -- The queue of pending deposits is empty.
    (noDeposits : (state.pendingDeposits electra).data = #[])
    -- The queue of pending consolidations is empty.
    (noConsolidations : (state.pendingConsolidations electra).data = #[])
    -- A position, its validator and balance, and a bound on the scores.
    {index : Nat} {validator : Validator} {balance : Gwei} {bound : Nat}
    -- The position holds `validator`.
    (found : state.validators.data[index]? = some validator)
    -- The validator is compounding, unslashed, queued and active, with no exit, at the cap.
    (atCap : AtCapElectra preset (getCurrentEpoch state) validator)
    -- Its balance is `balance`.
    (held : state.balances.data[index]? = some balance)
    -- Every inactivity score is at most the bound.
    (scored : ∀ score ∈ (state.inactivityScores (Nat.le_trans (by decide) electra)).data,
      score.toNat ≤ bound)
    -- The balance is at least the cap plus the penalty at the bound plus the score bias.
    (funded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      preset.capPenalty config preset.MAX_EFFECTIVE_BALANCE_ELECTRA
        (bound + config.INACTIVITY_SCORE_BIAS.toNat) ≤ balance.toNat) :
    -- The keys of the registry stay.
    validatorKeys ready = validatorKeys state ∧
      -- The queues stay empty.
      (ready.pendingDeposits electra).data = #[] ∧
      (ready.pendingConsolidations electra).data = #[] ∧
      -- The record at the position stays.
      ready.validators.data[index]? = some validator ∧
      -- The position holds a balance `left` after, which loses at most that penalty.
      ∃ left, ready.balances.data[index]? = some left ∧
        balance.toNat ≤ left.toNat + preset.capPenalty config preset.MAX_EFFECTIVE_BALANCE_ELECTRA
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
  -- Justification and the scores keep the registry, the balances, the slot and the queues.
  have j1 := processJustificationAndFinalization_eq (action_cases.mp e1)
  have v1 : s1.validators = state.validators := by rw [j1]
  have b1 : s1.balances = state.balances := by rw [j1]
  have t1 : s1.slot = state.slot := by rw [j1]
  have scores1 : s1.inactivityScores = state.inactivityScores := by rw [j1]
  have deposits1 : s1.pendingDeposits = state.pendingDeposits := by rw [j1]
  have consolidations1 : s1.pendingConsolidations = state.pendingConsolidations := by rw [j1]
  have i2 : processInactivityUpdates config s1 altair = .ok s2 := by
    simpa only [Edge, altair, ↓reduceDIte] using action_cases.mp e2
  have f2 := processInactivityUpdates_frame i2
  have v2 : s2.validators = s1.validators := by rw [f2]
  have b2 : s2.balances = s1.balances := by rw [f2]
  have t2 : s2.slot = s1.slot := by rw [f2]
  have deposits2 : s2.pendingDeposits = s1.pendingDeposits := by rw [f2]
  have consolidations2 : s2.pendingConsolidations = s1.pendingConsolidations := by rw [f2]
  have scored2 := processInactivityUpdates_scoreBound i2 (by rw [scores1]; exact scored)
  -- The rewards take at most one penalty.
  have r3 : processRewardsAndPenalties config s2 = .ok s3 := action_cases.mp e3
  have f3 := processRewardsAndPenalties_frame r3
  have v3 : s3.validators = s2.validators := by rw [f3]
  have t3 : s3.slot = s2.slot := by rw [f3]
  have deposits3 : s3.pendingDeposits = s2.pendingDeposits := by rw [f3]
  have consolidations3 : s3.pendingConsolidations = s2.pendingConsolidations := by rw [f3]
  have found2 : s2.validators.data[index]? = some validator := by rw [v2, v1]; exact found
  have held2 : s2.balances.data[index]? = some balance := by rw [b2, b1]; exact held
  obtain ⟨left, held3, lost⟩ := rewards_atCap altair beforeGloas quotients r3 found2
    (by rw [atCap.capped]; exact UInt64.le_refl _) held2 scored2
  have found3 : s3.validators.data[index]? = some validator := by rw [v3]; exact found2
  -- The registry updates keep the validator, its keys, the balances and the queues.
  have r4 : processRegistryUpdates config s3 = .ok s4 := action_cases.mp e4
  have epoch3 : getCurrentEpoch s3 = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [t3, t2, t1]
  have found4 := registry_atCapElectra electra ejection r4 found3 (epoch3 ▸ atCap)
  obtain ⟨_, _, _, written⟩ := processRegistryUpdates_writes r4
  have b4 : s4.balances = s3.balances := by rw [written]
  have deposits4 : s4.pendingDeposits = s3.pendingDeposits := by rw [written]
  have consolidations4 : s4.pendingConsolidations = s3.pendingConsolidations := by rw [written]
  have keys4 : validatorKeys s4 = validatorKeys s3 :=
    ((frame_processRegistryUpdates r4).pubkeysPrefix.eq_of_length_le
      (by simp [validatorKeys, (sameSizes_processRegistryUpdates r4).1])).symm
  -- The slashings keep the balance of the unslashed validator.
  have r5 : processSlashings s4 = .ok s5 := action_cases.mp e5
  have f5 := processSlashings_frame r5
  have v5 : s5.validators = s4.validators := by rw [f5]
  have deposits5 : s5.pendingDeposits = s4.pendingDeposits := by rw [f5]
  have consolidations5 : s5.pendingConsolidations = s4.pendingConsolidations := by rw [f5]
  have held5 : s5.balances.data[index]? = some left := by
    rw [slashings_atCap beforeGloas r5 found4 atCap.unslashed, b4]
    exact held3
  -- The empty queues of pending deposits and consolidations keep the state and stay empty.
  have same6 := same_action altair beforeGloas (by simp) e6
  have r7 : processPendingDeposits config checks s6 electra = .ok s7 := by
    simpa only [Edge, electra, ↓reduceDIte] using action_cases.mp e7
  have noDeposits6 : (s6.pendingDeposits electra).data = #[] := by
    rw [same6.2.2.2.1, deposits5, deposits4, deposits3, deposits2, deposits1, noDeposits]
  obtain ⟨v7, b7, noDeposits7, consolidations7⟩ := pendingDeposits_of_empty electra r7 noDeposits6
  have r8 : processPendingConsolidations s7 electra = .ok s8 := by
    simpa only [Edge, electra, ↓reduceDIte] using action_cases.mp e8
  have noConsolidations7 : (s7.pendingConsolidations electra).data = #[] := by
    rw [consolidations7, same6.2.2.2.2, consolidations5, consolidations4, consolidations3,
      consolidations2, consolidations1, noConsolidations]
  obtain ⟨v8, b8, deposits8, noConsolidations8⟩ :=
    pendingConsolidations_of_empty electra r8 noConsolidations7
  -- The effective balance updates keep the validator at the cap.
  have same9 := same_action altair beforeGloas (by simp) e9
  have r10 : processEffectiveBalanceUpdates s9 = .ok s10 := action_cases.mp e10
  have f10 := processEffectiveBalanceUpdates_frame r10
  have b10 : s10.balances = s9.balances := by rw [f10]
  have deposits10 : s10.pendingDeposits = s9.pendingDeposits := by rw [f10]
  have consolidations10 : s10.pendingConsolidations = s9.pendingConsolidations := by rw [f10]
  have keys10 : validatorKeys s10 = validatorKeys s9 :=
    ((mutatorEpochFrameLaws.toEpochStepLaws.epochEdge (by decide) e10).pubkeysPrefix.eq_of_length_le
      (by simp [validatorKeys, (loadKeptLaws.epochEdge (by decide) e10).1])).symm
  have found9 : s9.validators.data[index]? = some validator := by
    rw [same9.1, v8, v7, same6.1, v5]
    exact found4
  have held9 : s9.balances.data[index]? = some left := by
    rw [same9.2.1, b8, b7, same6.2.1]
    exact held5
  have high : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ left.toNat := by omega
  have whole : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
    have := congrArg UInt64.toNat aligned.2.2
    rwa [UInt64.toNat_mod] at this
  have found10 := effective_atCap r10 found9
    (by simp only [maxEffectiveBalanceAtFork, electra, ↓reduceIte, getMaxEffectiveBalance,
      atCap.compounding]) whole atCap.capped held9 high
  -- The last four stages keep the registry, the balances and the queues.
  have same11 := same_action altair beforeGloas (by simp) e11
  have same12 := same_action altair beforeGloas (by simp) e12
  have same13 := same_action altair beforeGloas (by simp) e13
  have same14 := same_action altair beforeGloas (by simp) e14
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
  · rw [same14.2.2.2.1, same13.2.2.2.1, same12.2.2.2.1, same11.2.2.2.1, deposits10,
      same9.2.2.2.1, deposits8, noDeposits7]
  · rw [same14.2.2.2.2, same13.2.2.2.2, same12.2.2.2.2, same11.2.2.2.2, consolidations10,
      same9.2.2.2.2, noConsolidations8]
  · rw [same14.1, same13.1, same12.1, same11.1]
    exact found10
  · rw [same14.2.1, same13.2.1, same12.2.1, same11.2.1, b10]
    exact held9

/-- From Electra before Gloas, a validator at the cap keeps its record through the epoch.

The queues of pending deposits and consolidations must be empty, and they stay so. -/
theorem processEpoch_atCapElectra
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    -- The two caps and the least activation balance of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The cap from Electra must be above the ejection balance.
    (ejection : config.EJECTION_BALANCE < preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The inactivity penalty quotients of Altair and Bellatrix must be positive.
    (quotients : 0 < min preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR.toNat
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- The epoch processing takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after)
    -- The queue of pending deposits is empty.
    (noDeposits : (state.pendingDeposits electra).data = #[])
    -- The queue of pending consolidations is empty.
    (noConsolidations : (state.pendingConsolidations electra).data = #[])
    -- A position, its validator and balance, and a bound on the scores.
    {index : Nat} {validator : Validator} {balance : Gwei} {bound : Nat}
    -- The position holds `validator`.
    (found : state.validators.data[index]? = some validator)
    -- The validator is compounding, unslashed, queued and active, with no exit, at the cap.
    (atCap : AtCapElectra preset (getCurrentEpoch state) validator)
    -- Its balance is `balance`.
    (held : state.balances.data[index]? = some balance)
    -- Every inactivity score is at most the bound.
    (scored : ∀ score ∈ (state.inactivityScores (Nat.le_trans (by decide) electra)).data,
      score.toNat ≤ bound)
    -- The balance is at least the cap plus the penalty at the bound plus the score bias.
    (funded : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      preset.capPenalty config preset.MAX_EFFECTIVE_BALANCE_ELECTRA
        (bound + config.INACTIVITY_SCORE_BIAS.toNat) ≤ balance.toNat) :
    -- The keys of the registry stay.
    validatorKeys after = validatorKeys state ∧
      -- The queues stay empty.
      (after.pendingDeposits electra).data = #[] ∧
      (after.pendingConsolidations electra).data = #[] ∧
      -- The record at the position stays.
      after.validators.data[index]? = some validator ∧
      -- The position holds a balance `left` after, which loses at most that penalty.
      ∃ left, after.balances.data[index]? = some left ∧
        balance.toNat ≤ left.toNat + preset.capPenalty config preset.MAX_EFFECTIVE_BALANCE_ELECTRA
          (bound + config.INACTIVITY_SCORE_BIAS.toNat) := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  obtain ⟨ready, synced, head, e1, tail⟩ := processEpoch_cut .syncCommittees computed
  obtain ⟨keys, deposits, consolidations, kept, left, leftHeld, lost⟩ :=
    run_readyStages_atCapElectra electra beforeGloas aligned ejection quotients
      (run_ok_iff.mpr head) noDeposits noConsolidations found atCap held scored funded
  -- The sync committee and lookahead updates keep the registry, the balances and the queues.
  have same1 := same_action altair beforeGloas (by simp) e1
  cases tail; rename_i moved e2 tail
  have same2 := same_action altair beforeGloas (by simp) e2
  -- Before Gloas, the stages after them keep the state.
  have last := tail.eq_of_lt_startsAt beforeGloas (by decide)
  refine ⟨?_, ?_, ?_, ?_, left, ?_, lost⟩
  · unfold validatorKeys
    rw [last, same2.1, same1.1]
    exact keys
  · rw [last, same2.2.2.2.1, same1.2.2.2.1, deposits]
  · rw [last, same2.2.2.2.2, same1.2.2.2.2, consolidations]
  · rw [last, same2.1, same1.1]
    exact kept
  · rw [last, same2.2.1, same1.2.1]
    exact leftHeld

end EthLib.Consensus
