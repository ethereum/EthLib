module

public import EthLib.Consensus.Proofs.Transition.BalanceCappedBlock
public import EthLib.Consensus.Proofs.Transition.InactivityLeakRun
public import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
import EthLib.Base.Proofs.Nat
import Batteries.Data.UInt

/-!
# Proofs: the voters of a leak keep a stake read at the start of the run

The bound on an inactivity leak compares the stake of the absent validators with that of the voters.

This module states that bound with the stake of the voters read at the start of the run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The lesser of a balance and a cap, rounded down to a whole number of increments. -/
def cappedFloor (preset : Preset) (cap balance : Gwei) : Nat :=
  (min balance cap).toNat - (min balance cap).toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- An updated effective balance is at least the old one or the rounded capped balance.

The cap is the largest effective balance that the update takes. -/
theorem min_le_updatedEffectiveBalance {cap balance effective updated : Gwei}
    (computed : updatedEffectiveBalance preset cap balance effective = .ok updated) :
    min effective.toNat (cappedFloor preset cap balance) ≤ updated.toNat := by
  -- The effective balance stays, or becomes its rounded balance, at most its cap.
  rcases updatedEffectiveBalance_cases computed with rfl | rfl
  · exact Nat.min_le_left _ _
  refine Nat.le_trans (Nat.min_le_right _ _) ?_
  rw [cappedFloor, UInt64.toNat_min, UInt64.toNat_min, toNat_rounded]
  exact Nat.le_min.mpr ⟨rounded_mono _ (Nat.min_le_left _ _),
    Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_right _ _)⟩

/-- A larger capped balance stays at least as large once rounded down to an increment. -/
theorem cappedFloor_mono {cap low high : Gwei} (le : min low cap ≤ min high cap) :
    cappedFloor preset cap low ≤ cappedFloor preset cap high :=
  rounded_mono _ (UInt64.le_iff_toNat_le.mp le)

/-- From Altair, a leak run keeps a voter's effective balance at or above a start bound. -/
theorem effectiveBalance_ge_of_voterRun
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The run visits a state before each of its epoch transitions.
    {states slotted : Nat → BeaconState preset fork} {epochs index : Nat}
    {key : Cryptography.Bls.BLSPubkey}
    -- The slot that leaves each such state ends an epoch.
    (ends : ∀ t < epochs, ((states t).slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    -- That slot leads to a second state.
    (epochSlot : ∀ t < epochs, advanceSlot config checks (states t) = .ok (slotted t))
    -- Between them the voter takes only steps that cannot lower the lesser of its balance and cap.
    (steps : ∀ t < epochs,
      Relation.ReflTransGen (VoterStep config checks index key) (slotted t) (states (t + 1)))
    -- The registry stays within its limit.
    (within : ∀ t < epochs, (states t).RegistryWithinLimit)
    -- Each epoch transition starts in a leak.
    (leak : ∀ t < epochs, isInInactivityLeak (states t) = .ok true)
    -- Each epoch transition does not raise the finalized epoch.
    (stalled : ∀ t < epochs,
      (slotted t).finalizedCheckpoint.epoch ≤ (states t).finalizedCheckpoint.epoch)
    -- At each visited state the voter is unslashed.
    (unslashed : ∀ t < epochs, ∀ validator,
      (states t).validators.data[index]? = some validator → validator.slashed = false)
    -- At each visited state the voter votes when it is eligible.
    (voted : ∀ t < epochs, ∀ validator,
      (states t).validators.data[index]? = some validator →
        -- Suppose it is eligible at a visited state.
        isEligibleValidator (getPreviousEpoch (states t)) validator = .ok true →
        -- Then its flags of the previous epoch there have the timely source and target.
        ∃ flags, ((states t).previousEpochParticipation altair).data[index]? = some flags ∧
          hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = true)
    -- At each visited state, no pending consolidation has it as its source.
    (unsourced : ∀ t < epochs, ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ ((states t).pendingConsolidations electra).data,
        consolidation.sourceIndex.toNat ≠ index)
    -- At the start of the run, the registry holds `validator` at `index`.
    {validator : Validator} (found : (states 0).validators.data[index]? = some validator)
    -- The key is that of the voter at the start of the run.
    (keyed : validator.pubkey = key)
    -- At the start, its balance is `balance`.
    {balance : Gwei} (held : (states 0).balances.data[index]? = some balance) :
    -- Then at the end of the run the voter keeps its position.
    ∃ now, (states epochs).validators.data[index]? = some now ∧
      -- Its effective balance is at least its starting one or its starting rounded capped balance.
      min validator.effectiveBalance.toNat
        -- The capped balance is the lesser of balance and cap, rounded down to an increment.
        (cappedFloor preset
          -- The cap there is its largest effective balance at the start.
          (maxEffectiveBalanceAtFork preset fork validator) balance) ≤
        now.effectiveBalance.toNat := by
  -- The stake of a voter is its effective balance, so it changes only at the epoch transitions.
  --
  -- Along the run the voter keeps its key and cap, its capped balance does not fall.
  have kept : ∀ t ≤ epochs, ∃ current later,
      (states t).validators.data[index]? = some current ∧ current.pubkey = key ∧
      maxEffectiveBalanceAtFork preset fork current =
        maxEffectiveBalanceAtFork preset fork validator ∧
      (states t).balances.data[index]? = some later ∧
      (min balance (maxEffectiveBalanceAtFork preset fork validator)).toNat ≤
        (min later (maxEffectiveBalanceAtFork preset fork validator)).toNat ∧
      min validator.effectiveBalance.toNat
        (cappedFloor preset (maxEffectiveBalanceAtFork preset fork validator) balance) ≤
        current.effectiveBalance.toNat := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨validator, balance, found, keyed, rfl, held, Nat.le_refl _,
        Nat.min_le_left _ _⟩
    | succ t step =>
      intro bound
      have during : t < epochs := by omega
      obtain ⟨current, later, atCurrent, currentKey, currentCap, atLater, capLow, effectiveLow⟩ :=
        step (by omega)
      obtain ⟨before, settled, effective, now, atBefore, atSettled, raised, effectiveOk, atNow,
        nowEffective, nowKey, nowCredentials⟩ :=
        voterEpoch_advanceSlot altair (epochSlot t during) (ends t during) (within t during)
          (leak t during) (stalled t during) atCurrent (unslashed t during current atCurrent)
          (voted t during current atCurrent) (unsourced t during)
      rw [atLater, Option.some.injEq] at atBefore
      subst atBefore
      -- Between epoch transitions, the steps of a voter do not lower its capped balance.
      obtain ⟨final, atFinal, finalKey, finalEffective, finalCap, capped⟩ :=
        voterSteps_kept (steps t during) atNow (nowKey.trans currentKey)
      have nowCap := (maxEffectiveBalanceAtFork_of_credentials (preset := preset)
        (fork := fork) nowCredentials).trans currentCap
      rw [nowCap] at capped finalCap
      rw [currentCap] at effectiveOk
      obtain ⟨last, atLast, settledLow⟩ := capped settled atSettled
      have settledNat := UInt64.le_iff_toNat_le.mp settledLow
      have raisedNat := UInt64.le_iff_toNat_le.mp raised
      rw [UInt64.toNat_min, UInt64.toNat_min] at settledNat capLow
      have floorLow := cappedFloor_mono (preset := preset)
        (cap := maxEffectiveBalanceAtFork preset fork validator) (low := balance)
        (high := settled) (UInt64.le_iff_toNat_le.mpr (by
          rw [UInt64.toNat_min, UInt64.toNat_min]; omega))
      have updatedLow := min_le_updatedEffectiveBalance effectiveOk
      refine ⟨final, last, atFinal, finalKey, finalCap, atLast, ?_, ?_⟩
      · rw [UInt64.toNat_min, UInt64.toNat_min]
        omega
      · rw [finalEffective, nowEffective]
        omega
  obtain ⟨current, -, atCurrent, -, -, -, -, low⟩ := kept epochs (Nat.le_refl _)
  exact ⟨current, atCurrent, low⟩

/-- A leak run stops leaking, raises finality, or leaves the voters two thirds of the stake. -/
theorem twoThirds_of_leakRun_start
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The mixes must span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The increment must be positive and at most the upward band, as on mainnet.
    (bands : preset.IncrementWithinUpwardBand)
    -- The score bias must be positive.
    (biasPos : 0 < config.INACTIVITY_SCORE_BIAS.toNat)
    -- The penalty quotient must be positive.
    (quotientPos : 0 < (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
    -- The activation balance is at most the compounding cap, in the mainnet and minimal presets.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The activation balance and caps are multiples of the increment, as in mainnet and minimal.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The visited states and the states after their epoch slots all belong to one fork.
    {states slotted : Nat → BeaconState preset fork}
    -- The run lasts `epochs` epochs; `threshold` and `start` bound the absent validators.
    {epochs threshold start : Nat}
    -- The voters and the absent validators are lists of indices, and `keys` gives absent keys.
    {voters : List ValidatorIndex} {absents : List Nat}
    {keys : Nat → Cryptography.Bls.BLSPubkey}
    -- Each voter has a given key and a starting stake.
    {voterKeys : ValidatorIndex → Cryptography.Bls.BLSPubkey} {stake : ValidatorIndex → Nat}
    {total voterTotal : Gwei}
    -- The run visits a state before each epoch transition, and the slot leaving it ends an epoch.
    (ends : ∀ t < epochs, ((states t).slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    -- That slot runs the epoch transition, and leads to a second state.
    (epochSlot : ∀ t < epochs, advanceSlot config checks (states t) = .ok (slotted t))
    -- Steps that credit nothing to any absent validator then lead to the next visited state.
    (quiet : ∀ j ∈ absents, ∀ t < epochs,
      Relation.ReflTransGen (QuietStep config checks j (keys j)) (slotted t) (states (t + 1)))
    -- The registry stays within its limit, up to the final state.
    (within : ∀ t ≤ epochs, (states t).RegistryWithinLimit)
    -- From Electra, no pending deposit of a visited state carries the key of an absent validator.
    (unnamed : ∀ j ∈ absents, ∀ t < epochs, ∀ electra : .pectra ≤ fork,
      ∀ deposit ∈ ((states t).pendingDeposits electra).data,
        depositRegistryKey fork deposit.pubkey ≠ keys j)
    -- From Electra, no pending consolidation of a visited state targets an absent validator.
    (untargeted : ∀ t < epochs, ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ ((states t).pendingConsolidations electra).data,
        consolidation.targetIndex.toNat ∉ absents)
    -- An absent validator is eligible above the threshold, so on mainnet it exits at or below it.
    (absent : ∀ j ∈ absents, ∀ t < epochs, ∀ validator,
      (states t).validators.data[j]? = some validator →
        threshold < validator.effectiveBalance.toNat →
        isEligibleValidator (getPreviousEpoch (states t)) validator = .ok true ∧
          -- The validator then misses the target in its flags of the previous epoch.
          ∀ flags, ((states t).previousEpochParticipation altair).data[j]? = some flags →
            hasFlag flags TIMELY_TARGET_FLAG_INDEX = false)
    -- Each absent validator has a validator record and a balance at the start.
    (started : ∀ j ∈ absents, ∃ validator balance,
      -- It is in the registry at the start, with its key.
      (states 0).validators.data[j]? = some validator ∧ validator.pubkey = keys j ∧
      -- Its balance at the start is `balance`.
      (states 0).balances.data[j]? = some balance ∧
      -- At the start its effective balance is a whole number of increments.
      validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
      -- At the start its balance is at most its effective balance plus the upward band.
      (balance.toNat ≤ validator.effectiveBalance.toNat + preset.upwardBand ∨
        -- Otherwise its effective balance is at least its cap.
        maxEffectiveBalanceAtFork preset fork validator ≤ validator.effectiveBalance) ∧
      -- Its balance at the start is at most the common limit `start`.
      balance.toNat ≤ start)
    -- The threshold is a whole number of increments.
    (thresholdAligned : threshold % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The threshold plus one increment exceeds the downward band.
    (wide : preset.downwardBand < threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The voters are distinct.
    (distinct : voters.Nodup)
    -- Between epoch transitions, each voter takes only steps that cannot lower its capped balance.
    (steady : ∀ v ∈ voters, ∀ t < epochs,
      Relation.ReflTransGen (VoterStep config checks v.toNat (voterKeys v)) (slotted t)
        (states (t + 1)))
    -- At each visited state each voter is unslashed.
    (unslashed : ∀ v ∈ voters, ∀ t < epochs, ∀ validator,
      (states t).validators.data[v.toNat]? = some validator → validator.slashed = false)
    -- At each visited state each voter votes when it is eligible.
    (voted : ∀ v ∈ voters, ∀ t < epochs, ∀ validator,
      (states t).validators.data[v.toNat]? = some validator →
        -- Suppose a voter is eligible at a visited state.
        isEligibleValidator (getPreviousEpoch (states t)) validator = .ok true →
        -- Then its flags of the previous epoch there have the timely source and target.
        ∃ flags, ((states t).previousEpochParticipation altair).data[v.toNat]? = some flags ∧
          hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = true)
    -- At each visited state, no pending consolidation has a voter as its source.
    (unsourced : ∀ t < epochs, ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ ((states t).pendingConsolidations electra).data,
        consolidation.sourceIndex ∉ voters)
    -- Each voter has a validator record and a balance at the start.
    (voterStarted : ∀ v ∈ voters, ∃ validator balance,
      -- Each one is in the registry at the start, with its given key.
      (states 0).validators.data[v.toNat]? = some validator ∧ validator.pubkey = voterKeys v ∧
      -- Its balance at the start is `balance`.
      (states 0).balances.data[v.toNat]? = some balance ∧
      -- Its starting stake is at most its effective balance and its rounded capped balance there.
      stake v ≤ min validator.effectiveBalance.toNat
        (cappedFloor preset (maxEffectiveBalanceAtFork preset fork validator) balance))
    -- The voters' stake at the start, not the end, is at least twice the threshold per absent one.
    (strong : 2 * absents.length * threshold ≤ (voters.map stake).sum)
    -- In the final state, `total` only names the total active balance.
    (active : getTotalActiveBalance (states epochs) = .ok total)
    -- In the final state, `voterTotal` only names the total balance of the voters.
    (voting : getTotalBalance (states epochs) voters = .ok voterTotal)
    -- Each active validator of the final state is a voter or an absent validator.
    (covered : ∀ j (inside : j < (states epochs).validators.data.size),
      isActiveValidator (states epochs).validators.data[j] (getCurrentEpoch (states epochs)) =
        true → j.toUInt64 ∈ voters ∨ j ∈ absents)
    -- The run lasts at least the number of epochs of the trace bound.
    (long : leakEpochs (threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      -- The bias is the score bias; the count depends only on the threshold, `start` and constants.
      config.INACTIVITY_SCORE_BIAS.toNat
      -- Its divisor is the score bias times the penalty quotient.
      (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
      -- The amount to take is the common limit plus the downward band plus one.
      (start + preset.downwardBand + 1 -
        -- The threshold plus an increment, the floor of the bound, is subtracted from it.
        (threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤ epochs) :
    -- Either some visited state does not leak.
    (∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      -- Or the slot that leaves that state raises the finalized epoch.
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
      -- Otherwise twice the active balance in the final state is at most three times the voters'.
      2 * total.toNat ≤ 3 * voterTotal.toNat := by
  by_cases stopped : ∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch
  · exact .inl stopped
  simp only [not_exists, not_and, not_or, ne_eq, not_not, UInt64.not_lt] at stopped
  have leak : ∀ t < epochs, isInInactivityLeak (states t) = .ok true :=
    fun t during => (stopped t during).1
  have stalled : ∀ t < epochs,
      (slotted t).finalizedCheckpoint.epoch ≤ (states t).finalizedCheckpoint.epoch :=
    fun t during => (stopped t during).2
  -- Each voter ends the run with an effective balance at least its starting stake.
  have each : ∀ v ∈ voters, stake v ≤ balanceAt (states epochs) v.toNat := by
    intro v member
    obtain ⟨validator, balance, found, keyed, held, low⟩ := voterStarted v member
    obtain ⟨now, atNow, high⟩ := effectiveBalance_ge_of_voterRun altair ends epochSlot
      (steady v member) (fun t during => within t (Nat.le_of_lt during)) leak stalled
      (unslashed v member) (voted v member)
      (fun t during electra consolidation listed same => unsourced t during electra consolidation
        listed (UInt64.toNat_inj.mp same ▸ member))
      found keyed held
    simp only [balanceAt, atNow, Option.map_some, Option.getD_some]
    omega
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp voting
  have summed : (voters.map stake).sum ≤ voterTotal.toNat := by
    rw [totalEq, Models.stake, List.sum_toFinset _ distinct]
    exact Nat.le_trans (List.sum_le_sum each) (Nat.le_max_right _ _)
  exact twoThirds_of_leakRun altair apart bands biasPos quotientPos compounding aligned ends
    epochSlot quiet within unnamed untargeted absent started thresholdAligned wide active voting
    covered (Nat.le_trans strong summed) long

end EthLib.Consensus
