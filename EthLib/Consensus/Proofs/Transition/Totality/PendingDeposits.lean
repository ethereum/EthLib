module

public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.Totality.Consolidations
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoad

/-!
# Proofs: the pending deposits of an epoch succeed under bounds

From Electra the epoch step reads the queue of pending deposits from its front.

It succeeds under bounds on the registry, the amounts and the churn.

The step after it, the pending consolidations, then succeeds too.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-- The check of a deposit signature always succeeds, whatever its verdict. -/
theorem isValidDepositSignature_exists_ok (config : Config) (checks : SignatureChecks)
    (pubkey : Cryptography.Bls.BLSPubkey) (credentials : Bytes32) (amount : Gwei)
    (signature : Cryptography.Bls.BLSSignature) :
    ∃ valid, isValidDepositSignature config checks pubkey credentials amount signature =
      .ok valid := by
  obtain ⟨domain, domainOk⟩ := computeDomain_total config DOMAIN_DEPOSIT
    config.GENESIS_FORK_VERSION (Vector.replicate 32 0)
  obtain ⟨root, rootOk⟩ := computeSigningRoot_total
    (DepositMessage.mk pubkey credentials amount) (SszType.AlwaysSized.sized _) domain
  simp [isValidDepositSignature, isValidDepositMessageSignature, domainOk, rootOk, liftSsz, bind,
    Except.bind, pure, Except.pure, Except.mapError]

/-- A new validator succeeds in a registry with room, with one entry per validator in each list. -/
theorem addValidatorToRegistry_exists_ok {state : BeaconState preset fork}
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state)
    (room : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (pubkey : Cryptography.Bls.BLSPubkey) (credentials : Bytes32) (amount : Gwei)
    (extras : DepositExtras) :
    ∃ after, addValidatorToRegistry state pubkey credentials amount extras = .ok after := by
  have small : state.validators.data.size < 2 ^ 64 :=
    Nat.lt_trans room preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  unfold BalancesMatch at matched
  -- A list with one entry per validator has room for one more, as the registry has.
  have fits : ∀ size, size = state.validators.data.size →
      withinBound (forkLimit .glamsterdam fork preset.VALIDATOR_REGISTRY_LIMIT.toNat none)
        (size + 1) :=
    fun _ same => withinBound_forkLimit_none fun _ => by omega
  -- The run pushes the new entry onto the end of each list.
  exact ⟨_, addValidatorToRegistry_eq_result
    { index := state.validators.data.size.toUInt64
      indexOk := by simpa using small
      validators := state.validators.push
        (getValidatorFromDeposit preset fork pubkey credentials amount extras) (fits _ rfl)
      validatorsOk := rfl
      position := state.validators.data.size
      positionOk := fun _ => rfl
      positionBefore := fun _ => matched.symm
      balances := ⟨state.balances.data.push amount, by rw [Array.size_push]; exact fits _ matched⟩
      balancesOk := fun i => by simp only [Array.getElem?_push, matched]
      previous := fun altair => ⟨(state.previousEpochParticipation altair).data.push 0,
        by rw [Array.size_push]; exact fits _ (sized altair).1⟩
      previousOk := fun altair i => by simp only [Array.getElem?_push, (sized altair).1]
      current := fun altair => ⟨(state.currentEpochParticipation altair).data.push 0,
        by rw [Array.size_push]; exact fits _ (sized altair).2⟩
      currentOk := fun altair i => by simp only [Array.getElem?_push, (sized altair).2]
      scores := fun altair => ⟨(state.inactivityScores altair).data.push 0,
        by rw [Array.size_push]; exact fits _ (scored altair)⟩
      scoresOk := fun altair i => by simp only [Array.getElem?_push, scored altair] }⟩

/-- A pending deposit succeeds in a registry with room, at every fork.

The sum of the balances plus its amount must be below `2^64`.

Each list of the registry must have one entry for each validator.

From PQ, the current epoch plus the least withdrawal delay must fit in 64 bits.

A legacy deposit reads that sum as the withdrawable epoch of the validator it makes. -/
theorem applyPendingDeposit_exists_ok_any_fork (config : Config) (checks : SignatureChecks)
    {state : BeaconState preset fork} (deposit : PendingDeposit)
    (withdrawable : .pq ≤ fork →
      (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state)
    (room : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (funded : balanceSum state + deposit.amount.toNat < 2 ^ 64) :
    ∃ after, applyPendingDeposit config checks state deposit = .ok after := by
  have small : state.validators.data.size < 2 ^ 64 :=
    Nat.lt_trans room preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  unfold applyPendingDeposit
  split
  · split
    · exact ⟨_, rfl⟩
    -- Before PQ the signature is checked, and from PQ the deposit is accepted.
    obtain ⟨valid, validOk⟩ : ∃ valid,
        depositSignatureAccepted config checks fork deposit = .ok valid := by
      unfold depositSignatureAccepted
      split
      · exact ⟨_, rfl⟩
      · exact isValidDepositSignature_exists_ok config checks deposit.pubkey
          deposit.withdrawalCredentials deposit.amount deposit.signature
    -- From PQ, the withdrawable epoch of a legacy key fits.
    have extrasOk : checkDepositExtras config state deposit = .ok () := by
      unfold checkDepositExtras
      split
      · rename_i legacy
        simp [addChecked_of_lt (withdrawable legacy.1), liftAccessor, liftArith, Except.mapError,
          discard, Functor.mapConst, Except.map]
      · rfl
    simp only [validOk, bind, Except.bind]
    cases valid
    · exact ⟨_, rfl⟩
    · simp only [extrasOk, ↓reduceIte]
      exact addValidatorToRegistry_exists_ok matched sized scored room _ _ _ _
  · rename_i position found
    obtain ⟨inside, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have converted := ofNatChecked_of_lt (Nat.lt_trans inside small)
    have toNat : position.toUInt64.toNat = position := by
      simpa using Nat.lt_trans inside small
    unfold BalancesMatch at matched
    have insideBalances : position.toUInt64.toNat < state.balances.data.size := by omega
    have le := balance_le_balanceSum state insideBalances
    have raised : increaseBalance state position.toUInt64 deposit.amount = .ok _ :=
      increaseBalance_eq_ok_iff.mpr ⟨insideBalances, by omega, rfl⟩
    simp only [liftAccessor, liftArith, converted, Except.mapError, bind, Except.bind, raised]
    exact ⟨_, rfl⟩

/-- A pending deposit succeeds in a registry with room.

The sum of the balances plus its amount must be below `2^64`.

Each list of the registry must have one entry for each validator.

The fork is before PQ, where a legacy deposit also needs its withdrawable epoch to fit. -/
theorem applyPendingDeposit_exists_ok (config : Config) (checks : SignatureChecks)
    {state : BeaconState preset fork} (deposit : PendingDeposit) (early : fork < .pq)
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state)
    (room : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (funded : balanceSum state + deposit.amount.toNat < 2 ^ 64) :
    ∃ after, applyPendingDeposit config checks state deposit = .ok after :=
  applyPendingDeposit_exists_ok_any_fork config checks deposit
    (absurd · (Nat.not_le_of_lt early)) matched sized scored room funded

/-- A pending deposit keeps the current epoch. -/
private theorem applyPendingDeposit_currentEpoch {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    getCurrentEpoch after = getCurrentEpoch state := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · rfl
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    rfl
  · simp only [getCurrentEpoch, addValidatorToRegistry_slot added]

/-- A new validator keeps one entry for each validator in the flags and the scores.

From Altair, it appends one entry to each list, and before Altair there are no such lists. -/
theorem addValidatorToRegistry_matches {state after : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey credentials amount extras = .ok after)
    (sized : ParticipationMatches state) (scored : InactivityScoresMatch state) :
    ParticipationMatches after ∧ InactivityScoresMatch after := by
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok computed
  -- A list with one entry per validator, with the new entry at the end, keeps one per validator.
  have grows {α : Type} {list list' : Array α} {value : α}
      (written : ∀ i, list'[i]? = if i = state.validators.data.size then some value else list[i]?)
      (full : list.size = state.validators.data.size) :
      list'.size = run.validators.data.size := by
    have pushed : list' = list.push value :=
      Array.ext_getElem? fun i => by rw [written, Array.getElem?_push, full]
    rw [pushed, run.validatorsOk, Array.size_push, Array.size_push, full]
  exact ⟨fun altair => ⟨grows (run.previousOk altair) (sized altair).1,
      grows (run.currentOk altair) (sized altair).2⟩,
    fun altair => grows (run.scoresOk altair) (scored altair)⟩

/-- A pending deposit keeps one entry for each validator in the flags and the scores. -/
theorem applyPendingDeposit_matches {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    (sized : ParticipationMatches state) (scored : InactivityScoresMatch state) :
    ParticipationMatches after ∧ InactivityScoresMatch after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact ⟨sized, scored⟩
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact ⟨sized, scored⟩
  · exact addValidatorToRegistry_matches added sized scored

/-- The pending deposits of an epoch keep one entry for each validator in the flags and scores. -/
theorem processPendingDeposits_matches {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after)
    (sized : ParticipationMatches state) (scored : InactivityScoresMatch state) :
    ParticipationMatches after ∧ InactivityScoresMatch after := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  have flags := foldlM_ok_invariant
    (fun s : BeaconState preset fork => ParticipationMatches s ∧ InactivityScoresMatch s)
    (fun _ _ _ before step => applyPendingDeposit_matches step before.1 before.2) ⟨sized, scored⟩
    run.applies
  exact flags

/-- A pass over the pending deposits succeeds under bounds on what it may still read. -/
private theorem passPendingDeposits_exists_ok
    -- The configuration, the checks, the stop condition, the next epoch and the churn available.
    (config : Config) (checks : SignatureChecks)
    (stop : PendingDeposit → Bool) (nextEpoch : Epoch) (available : Gwei) :
    -- For the deposits left, a state, the churn used, the count read and those postponed.
    ∀ (deposits : List PendingDeposit) (state : BeaconState preset fork) (processed : Gwei)
      (count : Nat) (postponed : Array PendingDeposit),
      (.pq ≤ fork → (getCurrentEpoch state).toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) →
      -- Each list of the registry has one entry for each validator.
      BalancesMatch state → ParticipationMatches state → InactivityScoresMatch state →
      -- The validators plus the deposits left are within the limit of the registry.
      state.validators.data.size + deposits.length ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat →
      -- The balances plus the amounts left are below `2^64`.
      balanceSum state + pendingAmount deposits < 2 ^ 64 →
      -- The churn used plus the amounts left is below `2^64`.
      processed.toNat + pendingAmount deposits < 2 ^ 64 →
      -- The pass succeeds.
      ∃ pass, passPendingDeposits config checks stop nextEpoch available state processed count
        postponed deposits = .ok pass
  | [], _, _, _, _, _, _, _, _, _, _, _ => ⟨_, rfl⟩
  | deposit :: rest, state, processed, count, postponed, withdrawable, matched, sized, scored,
      room, funded, used => by
    have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
    have small : state.validators.data.size < 2 ^ 64 := by
      simp only [List.length_cons] at room
      omega
    have split : pendingAmount (deposit :: rest) = deposit.amount.toNat + pendingAmount rest := by
      simp [pendingAmount]
    rw [split] at funded used
    simp only [List.length_cons] at room
    unfold passPendingDeposits
    simp only [bind, Except.bind, pure, Except.pure]
    split
    · exact ⟨_, rfl⟩
    have status : liftAccessor (depositTargetStatus state nextEpoch deposit.pubkey) =
        .ok (match state.validators.data.find? (·.pubkey == depositRegistryKey fork deposit.pubkey)
          with
          | some validator => (decide (validator.exitEpoch.toNat < 2 ^ 64 - 1),
              decide (validator.withdrawableEpoch.toNat < nextEpoch.toNat))
          | none => (false, false)) := by
      rw [depositTargetStatus_eq small]
      rfl
    rw [status]
    generalize (match state.validators.data.find? (·.pubkey ==
          depositRegistryKey fork deposit.pubkey) with
          | some validator => (decide (validator.exitEpoch.toNat < 2 ^ 64 - 1),
              decide (validator.withdrawableEpoch.toNat < nextEpoch.toNat))
          | none => (false, false)) = tests
    obtain ⟨exited, withdrawn⟩ := tests
    -- A deposit that the pass credits keeps the bounds for the deposits after it.
    have credit : ∀ processed' : Gwei, processed'.toNat + pendingAmount rest < 2 ^ 64 →
        ∃ next, applyPendingDeposit config checks state deposit = .ok next ∧
          ∃ pass, passPendingDeposits config checks stop nextEpoch available next processed'
            (count + 1) postponed rest = .ok pass := by
      intro processed' fits
      obtain ⟨next, nextOk⟩ := applyPendingDeposit_exists_ok_any_fork config checks deposit
        withdrawable matched sized scored (by omega) (by omega)
      have grown := (applyPendingDeposit_validators_size_le_and_mem nextOk).1
      have raised := balanceSum_applyPendingDeposit_le nextOk
      have kept := applyPendingDeposit_matches nextOk sized scored
      exact ⟨next, nextOk, passPendingDeposits_exists_ok config checks stop nextEpoch available
        rest next processed' (count + 1) postponed
        (by rw [applyPendingDeposit_currentEpoch nextOk]; exact withdrawable)
        ((applyPendingDeposit_kept nextOk).1 matched) kept.1 kept.2 (by omega) (by omega) fits⟩
    cases withdrawn
    · cases exited
      · have summed : liftAccessor (liftArith (addChecked processed deposit.amount)) =
            .ok (processed + deposit.amount) := by
          simp [addChecked_of_lt (by omega : processed.toNat + deposit.amount.toNat < 2 ^ 64),
            liftAccessor, liftArith, Except.mapError]
        have value : (processed + deposit.amount).toNat = processed.toNat + deposit.amount.toNat :=
          toNat_add_of_lt (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte, summed]
        split
        · exact ⟨_, rfl⟩
        · obtain ⟨next, nextOk, pass, passOk⟩ := credit (processed + deposit.amount) (by omega)
          simp only [nextOk, passOk]
          exact ⟨_, rfl⟩
      · obtain ⟨pass, passOk⟩ := passPendingDeposits_exists_ok config checks stop nextEpoch
          available rest state processed (count + 1) (postponed.push deposit) withdrawable matched
          sized scored (by omega) (by omega) (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte, passOk]
        exact ⟨_, rfl⟩
    · obtain ⟨next, nextOk, pass, passOk⟩ := credit processed (by omega)
      simp only [↓reduceIte, nextOk, passOk]
      exact ⟨_, rfl⟩

/-- From Electra, the cap on the churn of pending deposits, which Gloas changes. -/
def depositChurnCap (config : Config) (fork : Base.Fork) : Nat :=
  if .glamsterdam ≤ fork then config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat
  else config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat

/-- When the churn of deposits succeeds, it is at most the cap of its fork. -/
theorem depositChurnLimitAtFork_le_cap {config : Config} {state : BeaconState preset fork}
    {churn : Gwei} (computed : depositChurnLimitAtFork config state = .ok churn) :
    churn.toNat ≤ depositChurnCap config fork := by
  unfold depositChurnLimitAtFork at computed
  unfold depositChurnCap
  split at computed
  · simp only [getActivationChurnLimit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    rw [UInt64.min_def]
    split <;> rename_i chosen <;> simp only [UInt64.le_iff_toNat_le] at chosen <;> omega
  · simp only [getActivationExitChurnLimit, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    rw [UInt64.min_def]
    split <;> rename_i chosen <;> simp only [UInt64.le_iff_toNat_le] at chosen <;> omega

/-- The churn of deposits succeeds when the effective balances sum below `2^64`.

The registry must stay within its limit, and the churn quotient of deposits must not be 0.

The churn is then at most the cap of its fork. -/
theorem depositChurnLimitAtFork_exists_ok (config : Config) {state : BeaconState preset fork}
    (quotient : (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0)
    (within : state.RegistryWithinLimit)
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ churn, depositChurnLimitAtFork config state = .ok churn ∧
      churn.toNat ≤ depositChurnCap config fork := by
  obtain ⟨total, totalOk, -⟩ := getTotalActiveBalance_exists_ok within summed
  suffices exists_ok : ∃ churn, depositChurnLimitAtFork config state = .ok churn by
    obtain ⟨churn, churnOk⟩ := exists_ok
    exact ⟨churn, churnOk, depositChurnLimitAtFork_le_cap churnOk⟩
  unfold depositChurnLimitAtFork
  split <;> rename_i gloas <;> simp only [gloas, ↓reduceIte] at quotient
  · exact ⟨_, by simp [getActivationChurnLimit, getExitChurnLimit, totalOk, liftArith,
      divChecked, quotient, Except.mapError, bind, Except.bind, pure,
      Except.pure]; rfl⟩
  · exact ⟨_, by simp [getActivationExitChurnLimit, getBalanceChurnLimit, totalOk, liftArith,
      divChecked, quotient, Except.mapError, bind, Except.bind, pure,
      Except.pure]; rfl⟩

/-- From Electra, the pending deposits carry at most the churn carried before plus a cap.

The cap is that of the churn of deposits of its fork. -/
theorem processPendingDeposits_depositBalanceToConsume_le {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    (after.depositBalanceToConsume electra).toNat ≤
      (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork := by
  obtain ⟨_, _, _, _, _, _, churnOk, availableOk, _, _, _, _, _, carriedEq⟩ :=
    processPendingDeposits_pass computed
  have capped := depositChurnLimitAtFork_le_cap churnOk
  have value := (addChecked_ok_iff.mp (mapError_ok_iff.mp availableOk)).2
  rw [carriedEq]
  split <;> omega

/-- A pass over the pending consolidations changes only the balances. -/
private theorem passPendingConsolidations_fields
    -- The next epoch.
    {nextEpoch : Epoch} :
    -- For a list of consolidations, a state and the result of the pass.
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
      {result : BeaconState preset fork × Nat},
      -- The pass over the consolidations, from `state`, gives `result`.
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      -- The registry stays.
      result.1.validators = state.validators ∧
        -- The flags of both epochs and the inactivity scores stay.
        result.1.previousEpochParticipation = state.previousEpochParticipation ∧
        result.1.currentEpochParticipation = state.currentEpochParticipation ∧
        result.1.inactivityScores = state.inactivityScores ∧
        -- The pending deposits and the churn carried for them stay.
        result.1.pendingDeposits = state.pendingDeposits ∧
        result.1.depositBalanceToConsume = state.depositBalanceToConsume ∧
        -- The historical summaries stay.
        result.1.historicalSummaries = state.historicalSummaries ∧
        -- The slashed balances and the historical roots stay.
        result.1.slashings = state.slashings ∧
        result.1.historicalRoots = state.historicalRoots
  | [], _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | consolidation :: rest, state, result, computed => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      exact (passPendingConsolidations_fields (consolidations := rest) recur :)
    split at computed
    · cases computed
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    split at computed
    · cases computed
    rename_i recur
    cases computed
    obtain ⟨_, lowerSet⟩ := decreaseBalance_ok (liftAccessor_ok.mp loweredOk)
    obtain ⟨_, rfl⟩ := setBalance_ok lowerSet
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp raisedOk)
    exact (passPendingConsolidations_fields (consolidations := rest) recur :)

/-- The pending consolidations change only the balances and their own queue. -/
theorem processPendingConsolidations_fields
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- Two states.
    {state after : BeaconState preset fork}
    -- The pending consolidations take `state` to `after`.
    (computed : processPendingConsolidations state electra = .ok after) :
    -- The registry stays.
    after.validators = state.validators ∧
      -- The flags of both epochs and the inactivity scores stay.
      after.previousEpochParticipation = state.previousEpochParticipation ∧
      after.currentEpochParticipation = state.currentEpochParticipation ∧
      after.inactivityScores = state.inactivityScores ∧
      -- The pending deposits and the churn carried for them stay.
      after.pendingDeposits = state.pendingDeposits ∧
      after.depositBalanceToConsume = state.depositBalanceToConsume ∧
      -- The historical summaries stay.
      after.historicalSummaries = state.historicalSummaries ∧
      -- The slashed balances and the historical roots stay.
      after.slashings = state.slashings ∧
      after.historicalRoots = state.historicalRoots := by
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq computed
  exact passPendingConsolidations_fields passed

/-- A validator from a deposit has an effective balance at most its largest one.

Its largest one reads only its credentials, which it shares with the record it starts from. -/
private theorem getValidatorFromDeposit_capped (pubkey : Cryptography.Bls.BLSPubkey)
    (credentials : Bytes32) (amount : Gwei) (extras : DepositExtras) :
    (getValidatorFromDeposit preset fork pubkey credentials amount extras).effectiveBalance ≤
      maxEffectiveBalanceAtFork preset fork
        (getValidatorFromDeposit preset fork pubkey credentials amount extras) := by
  simp only [getValidatorFromDeposit, maxEffectiveBalanceAtFork, getMaxEffectiveBalance,
    hasCompoundingWithdrawalCredential]
  exact Std.min_le_right

/-- A validator from a deposit has an effective balance at most the amount of the deposit. -/
theorem getValidatorFromDeposit_effectiveBalance_le {extras : DepositExtras}
    (pubkey : Cryptography.Bls.BLSPubkey) (credentials : Bytes32) (amount : Gwei) :
    (getValidatorFromDeposit preset fork pubkey credentials amount extras).effectiveBalance ≤
      amount := by
  have mod : amount % preset.EFFECTIVE_BALANCE_INCREMENT ≤ amount := Base.Uint64.mod_le _ _
  exact UInt64.le_trans Std.min_le_left (UInt64.sub_le mod)

/-- A pending deposit keeps each effective balance at most the largest one of its validator. -/
private theorem applyPendingDeposit_capped {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork validator) :
    ∀ validator ∈ after.validators.data,
      validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork validator := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact capped
  · rw [increaseBalance_validators raised]
    exact capped
  · rw [addValidatorToRegistry_validators_eq_push added]
    intro validator member
    rcases Array.mem_push.mp member with old | rfl
    · exact capped validator old
    · exact getValidatorFromDeposit_capped _ _ _ _

/-- From Electra, the pending deposits succeed under bounds on the registry and the amounts. -/
theorem processPendingDeposits_total
    -- The configuration, the signature checks and a state.
    (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- From PQ, the current epoch plus the least withdrawal delay must fit in 64 bits.
    --
    -- A legacy deposit reads that sum as the withdrawable epoch of the validator it makes.
    (withdrawable : .pq ≤ fork →
      (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    -- The churn quotient of deposits must not be 0.
    (quotient : (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0)
    -- The validators plus the pending deposits must be within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- The registry has one balance for each validator.
    (matched : BalancesMatch state)
    -- From Altair, each list of participation flags has one entry for each validator.
    (sized : ParticipationMatches state)
    -- From Altair, the list of scores has one entry for each validator.
    (scored : InactivityScoresMatch state)
    -- Each effective balance is within its cap.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork validator)
    -- The sum of the balances plus the amounts in the queue must be below `2^64`.
    (funded : balanceSum state + pendingDepositSum state < 2 ^ 64)
    -- So must the sum of the effective balances, which the churn reads.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The churn carried from the last epoch plus the cap on the churn of deposits must fit too.
    (churned : (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    -- The current epoch plus one must fit in 64 bits.
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The first slot of the finalized epoch must fit in 64 bits.
    (finalized : state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- The pending deposits succeed with some `after`.
    ∃ after, processPendingDeposits config checks state electra = .ok after ∧
      -- The validators plus the pending deposits stay within the limit of the registry.
      registryLoad after ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
      -- There is still one balance for each validator.
      BalancesMatch after ∧
      -- The sum of the balances plus the amounts in the queue does not grow.
      balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state ∧
      -- The registry does not shrink.
      state.validators.data.size ≤ after.validators.data.size ∧
      -- The pending consolidations stay.
      after.pendingConsolidations electra = state.pendingConsolidations electra ∧
      -- The current epoch stays.
      getCurrentEpoch after = getCurrentEpoch state ∧
      -- From Altair each list of flags still has one entry for each validator.
      ParticipationMatches after ∧
      -- From Altair the list of scores still has one entry for each validator.
      InactivityScoresMatch after ∧
      -- The churn carried to the next epoch is at most the churn carried before plus the cap.
      (after.depositBalanceToConsume electra).toNat ≤
        (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork ∧
      -- Each effective balance stays at most the largest one of its validator.
      ∀ validator ∈ after.validators.data,
        validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork validator := by
  have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  have load := loaded
  unfold registryLoad at load
  simp only [electra, ↓reduceDIte] at load
  have within : state.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    omega
  have sums := funded
  unfold pendingDepositSum at sums
  simp only [electra, ↓reduceDIte] at sums
  obtain ⟨churn, churnOk, churnLe⟩ := depositChurnLimitAtFork_exists_ok config quotient within
    summed
  have nextOk := liftAccessor_liftArith_addChecked_one_ok fits
  have churnOk' : liftAccessor (depositChurnLimitAtFork config state) = .ok churn := by
    simp [churnOk, liftAccessor, Except.mapError]
  -- The churn is at most a cap of the configuration, which Gloas changes.
  have availableOk : liftAccessor (liftArith (addChecked (state.depositBalanceToConsume electra)
      churn)) = .ok (state.depositBalanceToConsume electra + churn) := by
    have added : addChecked (state.depositBalanceToConsume electra) churn =
        .ok (state.depositBalanceToConsume electra + churn) := addChecked_of_lt (by omega)
    simp [added, liftAccessor, liftArith, Except.mapError]
  have slotOk : liftAccessor (liftArith (computeStartSlotAtEpoch preset
      state.finalizedCheckpoint.epoch)) =
      .ok (state.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH) := by
    simp [computeStartSlotAtEpoch, mulChecked_of_lt finalized, liftAccessor, liftArith,
      Except.mapError]
  -- The pass reads the queue from its front.
  --
  -- A deposit to a known key adds its amount to a balance.
  --
  -- A deposit to a new key with a valid signature adds a validator.
  --
  -- Every amount it credits comes from the queue, and leaves it.
  --
  -- So the bound on the balances plus the queue leaves room for each credit.
  --
  -- The same bound keeps the running total of the amounts that the pass reads below `2^64`.
  --
  -- Each new validator takes the place of a deposit that leaves the queue.
  --
  -- So the bound on the validators plus the pending deposits leaves room for it.
  obtain ⟨pass, passOk⟩ := passPendingDeposits_exists_ok config checks
    (depositWaits state (state.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH))
    (getCurrentEpoch state + 1) (state.depositBalanceToConsume electra + churn)
    (state.pendingDeposits electra).data.toList state 0 0 #[] withdrawable matched sized scored
    (by simpa using load) (by omega) (by simpa using Nat.lt_of_le_of_lt (Nat.le_add_left _ _) sums)
  have used := passPendingDeposits_processed_le passOk (UInt64.zero_le)
  obtain ⟨after, computed⟩ : ∃ after, processPendingDeposits config checks state electra =
      .ok after := by
    unfold processPendingDeposits
    simp only [nextOk, churnOk', availableOk, slotOk, bind, Except.bind, passOk, pure,
      Except.pure]
    have subtracted : subChecked (state.depositBalanceToConsume electra + churn) pass.1.processed =
        .ok (state.depositBalanceToConsume electra + churn - pass.1.processed) :=
      subChecked_ok_iff.mpr ⟨UInt64.le_iff_toNat_le.mp used,
        UInt64.toNat_sub_of_le _ _ used⟩
    split
    · simp only [subtracted, liftAccessor, liftArith, Except.mapError]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have frame := frame_processPendingDeposits computed
  obtain ⟨run, rest⟩ := processPendingDeposits_applied computed
  have flags := processPendingDeposits_matches computed sized scored
  -- Each effective balance is within its cap before, and each deposit keeps it so.
  have bounded := foldlM_ok_invariant
    (fun s : BeaconState preset fork => ∀ validator ∈ s.validators.data,
      validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork validator)
    (fun _ _ _ before step => applyPendingDeposit_capped step before) capped run.applies
  refine ⟨after, computed, (processPendingDeposits_registryLoad_le computed).trans loaded,
    balancesMatch_processPendingDeposits computed matched, ?_, frame.registryGrows, ?_, ?_,
    ?_, ?_, processPendingDeposits_depositBalanceToConsume_le computed, ?_⟩
  · have total := processPendingDeposits_total_le computed
    unfold pendingDepositSum
    simpa only [electra, ↓reduceDIte] using total
  · exact congrFun (processPendingDeposits_pendingConsolidations computed) electra
  · simp only [getCurrentEpoch, frame.slot]
  · exact flags.1
  · exact flags.2
  · subst rest
    exact bounded

/-- The pending deposits, then the consolidations, succeed under bounds at every fork. -/
theorem processPendingBalances_total
    -- The configuration, the signature checks and a state.
    (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork)
    -- From PQ, the current epoch plus the least withdrawal delay must fit in 64 bits.
    --
    -- A legacy deposit reads that sum as the withdrawable epoch of the validator it makes.
    (withdrawable : .pq ≤ fork →
      (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    -- From Electra, the churn quotient of deposits must not be 0.
    (quotient : .pectra ≤ fork → (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0)
    -- The validators plus the pending deposits must be within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- The registry has one balance for each validator.
    (matched : BalancesMatch state)
    -- From Altair, each list of participation flags has one entry for each validator.
    (sized : ParticipationMatches state)
    -- From Altair, the list of scores has one entry for each validator.
    (scored : InactivityScoresMatch state)
    -- Each effective balance is within its cap.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork validator)
    -- The sum of the balances plus the amounts in the queue must be below `2^64`.
    (funded : balanceSum state + pendingDepositSum state < 2 ^ 64)
    -- So must the sum of the effective balances, which the churn reads.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- From Electra, the churn carried plus the cap on the churn of deposits must fit too.
    (churned : ∀ electra : .pectra ≤ fork,
      (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    -- From Electra, both indices of every queued consolidation must be in the registry.
    (inside : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.sourceIndex.toNat < state.validators.data.size ∧
        consolidation.targetIndex.toNat < state.validators.data.size)
    -- The current epoch plus one must fit in 64 bits.
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The first slot of the finalized epoch must fit in 64 bits.
    (finalized : state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- The pending deposits and consolidations succeed with some `after`.
    ∃ after, processPendingBalances config checks state = .ok after ∧
      -- The validators plus the pending deposits stay within the limit of the registry.
      registryLoad after ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧ BalancesMatch after ∧
      -- From Altair each list of flags keeps one entry for each validator.
      ParticipationMatches after ∧ InactivityScoresMatch after ∧
      -- The sum of the balances plus the amounts in the queue does not grow.
      balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state ∧
      -- The churn carried to the next epoch is at most the churn carried before plus the cap.
      (∀ electra : .pectra ≤ fork, (after.depositBalanceToConsume electra).toNat ≤
        (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork) ∧
      -- Each effective balance stays at most the largest one of its validator.
      ∀ validator ∈ after.validators.data,
        validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork validator := by
  unfold processPendingBalances
  split
  · rename_i electra
    obtain ⟨deposited, depositedOk, loaded', matched', sums, grown, consolidations, epoch,
      sized', scored', carried, bounded⟩ :=
      processPendingDeposits_total config checks state electra withdrawable (quotient electra)
        loaded matched sized scored capped funded summed (churned electra) fits finalized
    obtain ⟨after, afterOk⟩ := processPendingConsolidations_total deposited electra matched'
      (by omega) (by
        rw [consolidations]
        intro consolidation member
        have := inside electra consolidation member
        omega) (by rw [epoch]; exact fits)
    obtain ⟨validators, previous, current, scores, pending, churn, -⟩ :=
      processPendingConsolidations_fields afterOk
    have summedAfter := (processPendingConsolidations_kept afterOk).2
    refine ⟨after, by simp only [depositedOk, afterOk, bind, Except.bind], ?_,
      (frame_processPendingConsolidations afterOk).balancesMatch matched', ?_, ?_, ?_, ?_, ?_⟩
    · unfold registryLoad at loaded' ⊢
      rw [validators, pending]
      exact loaded'
    · intro altair
      rw [previous, current, validators]
      exact sized' altair
    · intro altair
      rw [scores, validators]
      exact scored' altair
    · unfold pendingDepositSum at sums ⊢
      rw [summedAfter, pending]
      exact sums
    · intro _
      rw [churn]
      exact carried
    · rw [validators]
      exact bounded
  -- Before Electra the step returns the state unchanged.
  · rename_i before
    exact ⟨state, rfl, loaded, matched, sized, scored, Nat.le_refl _,
      fun electra => absurd electra before, capped⟩

end EthLib.Consensus
