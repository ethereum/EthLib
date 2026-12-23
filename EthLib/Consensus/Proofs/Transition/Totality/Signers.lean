module

public import EthLib.Consensus.Proofs.Transition.Totality.Justification
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBeforeAltair
public import EthLib.Consensus.Proofs.Transition.FfgStake

/-!
# Proofs: the supply after one epoch, at every fork

One epoch raises the balances and the pending deposits by at most the issuance of a budget.

The bound before Altair is at least the bound from Altair, so it covers every fork.

It holds when the signers of the previous epoch hold at most the total active balance.

That condition holds when no pending attestation is left and no participation flag is set.

It also holds when each unslashed signer of the previous epoch is active in the current epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base EpochStage

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}
  {config : Config}

/-- The signers of the previous epoch hold at most the balance active in the current epoch.

A validator that exits at the epoch boundary still signs but is no longer active.

So this condition can fail.

A run of slots takes it as an assumption. -/
def SignersWithinActive (config : Config) (state : BeaconState preset fork) : Prop :=
  ∀ total, getTotalActiveBalance state = .ok total →
    -- Before Altair, they are the unslashed signers of pending attestations that match the source.
    (∀ before : fork < .altair, ∀ attestations attesters attestingBalance,
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations →
      getUnslashedAttestingIndices config state attestations = .ok attesters →
      getTotalBalance state attesters = .ok attestingBalance → attestingBalance ≤ total) ∧
    -- From Altair, they are, for each participation flag, the unslashed validators that set it.
    ∀ altair : .altair ≤ fork, ∀ flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length,
      ∀ indices participatingBalance,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices →
      getTotalBalance state indices = .ok participatingBalance → participatingBalance ≤ total

/-- The signers hold at most the total active balance when no one has signed.

Before Altair, both lists of pending attestations must be empty.

From Altair, no participation flag may be set in the previous or the current epoch. -/
theorem SignersWithinActive.of_quiet
    (pending : ∀ before : fork < .altair, (state.previousEpochAttestations before).data = #[] ∧
      (state.currentEpochAttestations before).data = #[])
    (unset : ∀ altair : .altair ≤ fork,
      (∀ flags ∈ (state.previousEpochParticipation altair).data, flags = 0) ∧
        ∀ flags ∈ (state.currentEpochParticipation altair).data, flags = 0) :
    SignersWithinActive config state := by
  intro total active
  refine ⟨fun before _ _ _ matching listed weighed => ?_,
    fun altair _ _ _ listed weighed => ?_⟩
  · exact attestingBalance_le_of_empty before (pending before).1 (pending before).2 matching
      listed weighed active
  · exact participatingBalance_le_of_unset altair (unset altair).1 (unset altair).2 listed
      weighed active

/-- From Altair, the signers hold at most the total active balance when each is still active.

It assumes that each unslashed validator with a flag of the previous epoch is active now. -/
theorem SignersWithinActive.of_signersActive (altair : .altair ≤ fork)
    (stay : ∀ (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) (indices : List ValidatorIndex),
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices →
      ∀ index ∈ indices, index ∈ getActiveValidatorIndices state (getCurrentEpoch state)) :
    SignersWithinActive config state := by
  intro total active
  refine ⟨fun before => absurd altair (Nat.not_le_of_lt before),
    fun _ flagIndex indices _ listed weighed => ?_⟩
  -- The signers are among the active validators, so they weigh at most as much.
  exact getTotalBalance_le_of_subset (getTotalActiveBalance_ok active)
    (stay flagIndex indices listed) weighed

/-- From Altair, the signers hold at most the total active balance, even when some left the set.

It assumes, per flag, that unslashed signers that left weigh at most active ones outside them. -/
theorem SignersWithinActive.of_stake_sdiff_le
    -- The state is at Altair or later.
    (altair : .altair ≤ fork)
    -- Assume, per flag, unslashed signers not active now weigh at most active ones outside them.
    (outweigh : ∀ (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length)
      (indices : List ValidatorIndex),
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices →
      Models.stake (fun index => balanceAt state index.toNat)
          (indices.toFinset \
            (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset) ≤
        Models.stake (fun index => balanceAt state index.toNat)
          ((getActiveValidatorIndices state (getCurrentEpoch state)).toFinset \ indices.toFinset)) :
    -- The signers of the previous epoch hold at most the total active balance.
    SignersWithinActive config state := by
  intro total active
  refine ⟨fun before => absurd altair (Nat.not_le_of_lt before),
    fun _ flagIndex indices participating listed weighed => ?_⟩
  -- Both sets weigh their common part, plus what each lacks of the other.
  have split := Models.stake_add_stake_sdiff (w := fun index => balanceAt state index.toNat)
    indices.toFinset (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset
  have outweighs := outweigh flagIndex indices listed
  rw [UInt64.le_iff_toNat_le, (getTotalBalance_ok_iff_stake.mp weighed).2.2,
    (getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok active)).2.2]
  omega

/-- Before Altair, the signers hold at most the total active balance when each is still active.

It assumes that each unslashed signer of a pending attestation of the previous epoch is active now.
-/
theorem SignersWithinActive.of_attestersActive (before : fork < .altair)
    (stay : ∀ (attestations : Array (PendingAttestation preset)) (attesters : List ValidatorIndex),
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations →
      getUnslashedAttestingIndices config state attestations = .ok attesters →
      ∀ index ∈ attesters, index ∈ getActiveValidatorIndices state (getCurrentEpoch state)) :
    SignersWithinActive config state := by
  intro total active
  refine ⟨fun _ attestations attesters _ matching listed weighed => ?_,
    fun altair => absurd altair (Nat.not_le_of_lt before)⟩
  -- The signers are among the active validators, so they weigh at most as much.
  exact getTotalBalance_le_of_subset (getTotalActiveBalance_ok active)
    (stay attestations attesters matching listed) weighed

/-- No unslashed validator that is active in the previous epoch exits at the current epoch.

A validator that exits then may sign in the previous epoch, yet it is not active in the current one.

It reads each such validator, signer or not, so that it reads only the registry and the slot.

A real chain has exits set, so the condition fails in the exit epoch of such a validator. -/
def NoExitAtBoundary (state : BeaconState preset fork) : Prop :=
  ∀ validator ∈ state.validators.data, validator.slashed = false →
    isActiveValidator validator (getPreviousEpoch state) = true →
      validator.exitEpoch ≠ getCurrentEpoch state

/-- Each unslashed validator active in the previous epoch is active in the current epoch.

It assumes that none of them exits at the current epoch. -/
theorem NoExitAtBoundary.isActiveValidator_currentEpoch (noExit : NoExitAtBoundary state)
    {validator : Validator} (member : validator ∈ state.validators.data)
    (unslashed : validator.slashed = false)
    (wasActive : isActiveValidator validator (getPreviousEpoch state) = true) :
    isActiveValidator validator (getCurrentEpoch state) = true := by
  have stays := noExit validator member unslashed wasActive
  -- The current epoch is the previous one or the next, and the exit is after the previous one.
  have previous := getPreviousEpoch_toNat state
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt] at wasActive ⊢
  have differ : validator.exitEpoch.toNat ≠ (getCurrentEpoch state).toNat :=
    fun same => stays (UInt64.toNat_inj.mp same)
  omega

/-- An unslashed index active in the previous epoch is active in the current epoch.

It assumes that no unslashed validator active in the previous epoch exits at the current epoch. -/
theorem NoExitAtBoundary.mem_getActiveValidatorIndices (noExit : NoExitAtBoundary state)
    {index : ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator)
    (unslashed : validator.slashed = false)
    (wasActive : isActiveAt state (getPreviousEpoch state) index.toNat = true) :
    index ∈ getActiveValidatorIndices state (getCurrentEpoch state) := by
  obtain ⟨other, read, wasActive⟩ := isActiveAt_eq_true_iff.mp wasActive
  have present := getValidator_eq_ok_iff.mp found
  obtain rfl : other = validator := Option.some.inj (read.symm.trans present)
  exact mem_getActiveValidatorIndices_of_isActiveAt (isActiveAt_eq_true_iff.mpr ⟨other, present,
    noExit.isActiveValidator_currentEpoch (Array.mem_of_getElem? present) unslashed wasActive⟩)

/-- From Altair, the signers hold at most the total active balance under a condition on the exits.

It assumes that no unslashed validator active in the previous epoch exits at the current epoch. -/
theorem NoExitAtBoundary.signersWithinActive (altair : .altair ≤ fork)
    (noExit : NoExitAtBoundary state) : SignersWithinActive config state := by
  refine .of_signersActive altair fun flagIndex indices listed index member => ?_
  -- A signer is active in the previous epoch and not slashed.
  obtain ⟨activeBefore, ⟨validator, found, unslashed⟩, -⟩ :=
    mem_getUnslashedParticipatingIndices listed index member
  have wasActive := isActiveAt_eq_true_iff.mpr ((mem_iff_of_getActiveValidatorIndicesChecked_ok
    (getActiveValidatorIndicesChecked_of_getUnslashedParticipatingIndices listed)).mp activeBefore)
  exact noExit.mem_getActiveValidatorIndices found unslashed wasActive

/-- At the genesis epoch no validator exits at the boundary.

The previous epoch is then the current one, and an active validator has its exit after it. -/
theorem NoExitAtBoundary.of_genesis (first : (getCurrentEpoch state).toNat = 0) :
    NoExitAtBoundary state := by
  intro validator _ _ active same
  rw [getPreviousEpoch_eq_of_genesis first, ← same] at active
  simp [isActiveValidator] at active

/-- The first three steps of the epoch raise a measure by at most the issuance of a budget. -/
theorem measure_le_of_head_of_signers {config : Config} {checks : SignatureChecks}
    -- The function `measure` is a measure of states.
    {measure : BeaconState preset fork → Nat}
    -- The deltas at one position raise the measure by at most the reward there.
    (raise : DeltasRaise measure)
    -- The measure reads only the registry, the balances and the queue of pending deposits.
    (reads : ReadsSupply measure)
    -- The registry must be within its limit.
    {budget : Nat} (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- One increment times the base reward factor fits in 64 bits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The sum of the effective balances fits in 64 bits.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The budget must be at least one increment and at least the sum of the effective balances.
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    -- From Altair, the lists of participation flags must have one entry for each validator.
    (sized : ParticipationMatches state)
    -- Before Altair, the committee and the signers of each recent pending attestation must succeed.
    (resolved : PendingResolved config state)
    -- The previous epoch's signers must hold at most the total active balance, true if none signed.
    (signers : SignersWithinActive config state)
    -- The steps of justification, inactivity and rewards take `state` to `after`.
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    -- The measure rises by at most the issuance of `budget` before Altair, the larger of the two.
    measure after ≤ measure state + preset.epochIssuanceBeforeAltair budget := by
  obtain ⟨total, active, _, totalLe⟩ := getTotalActiveBalance_exists_ok within summed
  have totalBudget : total.toNat ≤ budget := by
    rcases totalLe with rfl | le <;> omega
  obtain ⟨beforeSigned, altairSigned⟩ := signers total active
  by_cases altair : Fork.altair ≤ fork
  · -- From Altair, each flag has its participating validators and their balance.
    choose indices listed inside using fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
      getUnslashedParticipatingIndices_exists_ok within altair flagIndex.val.toUInt64
        (flagIndex_lt_eight flagIndex)
        (Or.inl rfl) sized
    choose participatingBalance weighed _ using fun flagIndex =>
      getTotalBalance_exists_ok (inside flagIndex) summed
    have raised := measure_le_of_head raise reads altair within increment perIncrement active
      (fun flagIndex => ⟨indices flagIndex, listed flagIndex, weighed flagIndex⟩)
      (fun flagIndex => altairSigned altair flagIndex _ _ (listed flagIndex) (weighed flagIndex))
      trace
    have issued := (preset.epochIssuance_le_epochIssuanceBeforeAltair total.toNat).trans
      (preset.epochIssuanceBeforeAltair_mono totalBudget)
    omega
  · -- Before Altair, the pending attestations that match the source have their signers.
    have before : fork < .altair := Nat.lt_of_not_le altair
    have matching := getMatchingSourceAttestations_eq_ok (state := state) before
      (Or.inl rfl)
    obtain ⟨attesters, listed, inside⟩ := getUnslashedAttestingIndices_exists_ok
      fun attestation member => resolved before attestation (mem_recent_of_mem_source member)
    obtain ⟨attestingBalance, weighed, _⟩ := getTotalBalance_exists_ok inside summed
    have raised := measure_le_of_head_of_lt_altair raise reads before within increment active
      matching listed weighed (beforeSigned before _ _ _ matching listed weighed) trace
    have issued := preset.epochIssuanceBeforeAltair_mono totalBudget
    omega

/-- One epoch raises the balances and the pending deposits by at most the issuance of a budget. -/
theorem processEpoch_supply_le_of_signers {config : Config} {checks : SignatureChecks}
    -- The registry must be within its limit.
    {budget : Nat} (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- One increment times the base reward factor fits in 64 bits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The sum of the effective balances fits in 64 bits.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The budget must be at least one increment and at least the sum of the effective balances.
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    -- From Altair, the lists of participation flags must have one entry for each validator.
    (sized : ParticipationMatches state)
    -- Before Altair, the committee and the signers of each recent pending attestation must succeed.
    (resolved : PendingResolved config state)
    -- The previous epoch's signers must hold at most the total active balance, true if none signed.
    (signers : SignersWithinActive config state)
    -- The epoch step succeeds with a state `after`.
    (computed : processEpoch config checks state = .ok after) :
    -- The balances plus pending deposits rise by at most the issuance of `budget` before Altair.
    balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuanceBeforeAltair budget := by
  obtain ⟨total, active, _, totalLe⟩ := getTotalActiveBalance_exists_ok within summed
  have totalBudget : total.toNat ≤ budget := by
    rcases totalLe with rfl | le <;> omega
  obtain ⟨beforeSigned, altairSigned⟩ := signers total active
  by_cases altair : Fork.altair ≤ fork
  · -- From Altair, each flag has its participating validators and their balance.
    choose indices listed inside using fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
      getUnslashedParticipatingIndices_exists_ok within altair flagIndex.val.toUInt64
        (flagIndex_lt_eight flagIndex)
        (Or.inl rfl) sized
    choose participatingBalance weighed _ using fun flagIndex =>
      getTotalBalance_exists_ok (inside flagIndex) summed
    have raised := processEpoch_supply_le altair within increment perIncrement active
      (fun flagIndex => ⟨indices flagIndex, listed flagIndex, weighed flagIndex⟩)
      (fun flagIndex => altairSigned altair flagIndex _ _ (listed flagIndex) (weighed flagIndex))
      computed
    have issued := (preset.epochIssuance_le_epochIssuanceBeforeAltair total.toNat).trans
      (preset.epochIssuanceBeforeAltair_mono totalBudget)
    omega
  · -- Before Altair, the pending attestations that match the source have their signers.
    have before : fork < .altair := Nat.lt_of_not_le altair
    have electra : ¬ Fork.pectra ≤ fork := fun electra =>
      altair (Nat.le_trans (by decide) electra)
    have matching := getMatchingSourceAttestations_eq_ok (state := state) before
      (Or.inl rfl)
    obtain ⟨attesters, listed, inside⟩ := getUnslashedAttestingIndices_exists_ok
      fun attestation member => resolved before attestation (mem_recent_of_mem_source member)
    obtain ⟨attestingBalance, weighed, _⟩ := getTotalBalance_exists_ok inside summed
    have raised := processEpoch_supply_le_of_lt_altair before within increment active matching
      listed weighed (beforeSigned before _ _ _ matching listed weighed) computed
    have issued := preset.epochIssuanceBeforeAltair_mono totalBudget
    simp only [pendingDepositSum, electra, ↓reduceDIte]
    omega

end EthLib.Consensus
