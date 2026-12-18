module

public import EthLib.Consensus.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Churn
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: deposit, PQ registration and exit of a new validator at Heze

At Heze a compounding deposit adds a validator at the end of the registry, and no registration.

Its PQ registration request then appends its registration.

Starting its exit removes exactly that registration.

[EIP-8483][eip-8483] defines the registration request.

[eip-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Base.Uint64 EthLib.Cryptography.Bls

variable {preset : Preset} {fork : Fork}

/-- Adding a validator leaves the PQ registrations of validators as they are. -/
private theorem addValidatorToRegistry_registrations {state after : BeaconState preset fork}
    {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    after.validatorPqRegistrations = state.validatorPqRegistrations := by
  unfold addValidatorToRegistry at computed
  split at computed
  · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
    rfl
  · split at computed <;> cases computed
    rfl

/-- Before PQ, a deposit to a fresh key with non-BLS credentials adds its validator. -/
private theorem applyPendingDeposit_of_new_compounding {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (heze : .hegota ≤ fork ∧ fork < .pq)
    (fresh : state.validators.data.findIdx?
      (·.pubkey == depositRegistryKey fork deposit.pubkey) = none)
    (nonBls : deposit.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
    (sigOk : isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
      deposit.amount deposit.signature = .ok true)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    addValidatorToRegistry state deposit.pubkey deposit.withdrawalCredentials deposit.amount
      (depositExtras config state deposit) = .ok after := by
  have early : fork < .pq := heze.2
  have hif : ¬ (.hegota ≤ fork ∧ deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :=
    fun both => nonBls both.2
  simp only [applyPendingDeposit, fresh, depositSignatureAccepted_of_lt_pq early deposit, sigOk,
    checkDepositExtras_of_lt_pq early deposit, hif, ↓reduceIte, bind, Except.bind] at computed
  exact computed

/-- A validator constructed from a deposit has the deposit's registry key. -/
private theorem getValidatorFromDeposit_pubkey (pubkey : BLSPubkey)
    (withdrawalCredentials : Bytes32)
    (amount : Gwei) (extras : DepositExtras) :
    (getValidatorFromDeposit preset fork pubkey withdrawalCredentials amount extras).pubkey =
      depositRegistryKey fork pubkey := rfl

/-- A key absent from a registry finds the validator appended by a push. -/
private theorem findValidatorByPubkey_push {state after : BeaconState preset fork}
    {validator : Validator} {pubkey : BLSPubkey}
    (hv : after.validators.data = state.validators.data.push validator)
    (fresh : findValidatorByPubkey state pubkey = none) (named : validator.pubkey = pubkey) :
    (findValidatorByPubkey after pubkey).map Fin.val = some state.validators.data.size := by
  unfold findValidatorByPubkey at fresh ⊢
  rw [hv, Array.findFinIdx?_push, fresh, named]
  simp

/-- A validator index beyond every registered index has no entry in the registration list. -/
private theorem findFinIdx?_validatorIndex_eq_none {registrations : Array ValidatorPQRegistration}
    {index : ValidatorIndex}
    (absent : ∀ r ∈ registrations, r.validatorIndex.toNat < index.toNat) :
    registrations.findFinIdx? (·.validatorIndex == index) = none := by
  rw [Array.findFinIdx?_eq_none_iff]
  intro r member htrue
  have same : r.validatorIndex = index := beq_iff_eq.mp htrue
  have valued : r.validatorIndex.toNat = index.toNat := by rw [same]
  have inside := absent r member
  omega

/-- At Heze the request of an unregistered, authorized validator, naming no target, appends it. -/
theorem processValidatorPqRegistrationRequest_registrations_ok
    {state : BeaconState preset fork} (heze : .hegota ≤ fork ∧ fork < .pq)
    {request : ValidatorPQRegistrationRequest} {pos : Fin state.validators.data.size}
    {index : ValidatorIndex} {validator : Validator}
    -- The key of the request finds the validator at `pos` first.
    (hit : findValidatorByPubkey state request.validatorPubkey = some pos)
    -- The validator at `index` is `validator`.
    (hv : state.validators.data[index.toNat]? = some validator)
    -- The position `pos` converts to `index`.
    (convert : ofNatChecked pos.val = .ok index)
    -- The validator has not started to exit.
    (exiting : validator.exitEpoch = FAR_FUTURE_EPOCH)
    -- Its credentials name an execution address.
    (execCred : hasExecutionWithdrawalCredential validator = true)
    -- That address sent the request.
    (address : credentialAddress validator.withdrawalCredentials = request.sourceAddress)
    -- The request names no target.
    (target : consolidationTarget request.pqData = none)
    -- No registration holds the key of the request.
    (fresh : (state.validatorPqRegistrations heze).data.any
      (fun r => pqKey r.pqData == pqKey request.pqData) = false)
    -- The validator has no registration.
    (absent : (state.validatorPqRegistrations heze).data.findFinIdx?
      (·.validatorIndex == index) = none) :
    -- The request appends the entry of the validator, with the slot of the state.
    processValidatorPqRegistrationRequest state heze request = .ok
      { state with validatorPqRegistrations := fun _ =>
        ⟨(state.validatorPqRegistrations heze).data.push
          ⟨index, request.pqData, index, request.sweepThreshold, state.slot⟩⟩ } := by
  have posNat : pos.val = index.toNat := ((ofNatChecked_ok_iff.mp convert).2).symm
  have atPosEq : state.validators.data[pos.val]? = some validator := by
    rw [posNat]; exact hv
  have atPos : state.validators.data[pos] = validator :=
    (Array.getElem?_eq_some_iff.mp atPosEq).2
  have hitAt : (state.validators.data[pos].exitEpoch == FAR_FUTURE_EPOCH) = true := by
    rw [atPos, exiting]; rfl
  have hitExec : hasExecutionWithdrawalCredential (state.validators.data[pos]) = true := by
    rw [atPos]; exact execCred
  have hitAddress :
      (credentialAddress (state.validators.data[pos]).withdrawalCredentials ==
        request.sourceAddress) = true := by
    rw [atPos, address]
    simp
  have freshOther : ((state.validatorPqRegistrations heze).data.any fun r =>
      r.validatorIndex != index && pqKey r.pqData == pqKey request.pqData) = false := by
    rw [Bool.eq_false_iff, ← Array.any_toList]
    intro hAny
    obtain ⟨r, hr, hmatch⟩ := List.any_eq_true.mp hAny
    have hkey := (Bool.and_eq_true_iff.mp hmatch).2
    have htrue : ((state.validatorPqRegistrations heze).data.any
        (fun r => pqKey r.pqData == pqKey request.pqData)) = true := by
      rw [← Array.any_toList]
      exact List.any_eq_true.mpr ⟨r, hr, hkey⟩
    rw [fresh] at htrue
    cases htrue
  dsimp only [processValidatorPqRegistrationRequest]
  rw [hit]
  dsimp only
  rw [convert]
  dsimp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure]
  rw [hitAt]
  simp only [↓reduceIte]
  rw [hitExec]
  simp only [↓reduceIte]
  rw [hitAddress]
  simp only [↓reduceIte]
  -- The request names no target, and no other validator has its key.
  have given : validatorPqRegistration? state.validators.data
      (state.validatorPqRegistrations heze).data state.slot (getCurrentEpoch state) index request =
        .ok (some ⟨index, request.pqData, index, request.sweepThreshold, state.slot⟩) := by
    unfold validatorPqRegistration?
    simp only [target]
    rw [freshOther]
    rfl
  rw [given]
  dsimp only
  rw [absent]

/-- The exit queue changes no PQ registration. -/
private theorem exitQueue_registrations {config : Config} {state after : BeaconState preset fork}
    {exitBalance : Gwei} {epoch : Epoch}
    (computed : exitEpochAndUpdateChurnAtFork config state exitBalance = .ok (after, epoch)) :
    after.validatorPqRegistrations = state.validatorPqRegistrations := by
  revert after epoch
  unfold exitEpochAndUpdateChurnAtFork
  split
  · rename_i electra
    intro after epoch computed
    obtain ⟨run, hout⟩ := computeExitEpochAndUpdateChurn_steps computed
    have hafter : after = run.result.1 := by
      have first := congrArg Prod.fst hout
      simpa using first
    rw [hafter]
  · rename_i notElectra
    intro after epoch computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    cases hq : exitQueueEpoch config state with
    | error err => rw [hq] at computed; cases computed
    | ok e =>
      rw [hq] at computed
      simp only [Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, -⟩ := computed
      rfl

/-- Replacing a validator changes no PQ registration. -/
private theorem setValidator_registrations {state after : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (computed : state.setValidator index validator = .ok after) :
    after.validatorPqRegistrations = state.validatorPqRegistrations := by
  obtain ⟨inside, rfl⟩ := setValidator_ok computed
  rfl

/-- An exit of a validator that has not started removes its first PQ registration.

The last registration takes its place. -/
theorem initiateValidatorExit_registrations {config : Config}
    {state after : BeaconState preset fork} {index : ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator)
    (notStarted : validator.exitEpoch = FAR_FUTURE_EPOCH)
    (computed : initiateValidatorExit config state index = .ok after) :
    after.validatorPqRegistrations =
      (fun heze => ⟨swapRemoveFirst (state.validatorPqRegistrations heze).data
        (·.validatorIndex == index)⟩) := by
  obtain ⟨exiting, found', cases⟩ := initiateValidatorExit_ok computed
  have sameValidator : exiting = validator := by
    rw [found] at found'
    exact ((Except.ok.injEq validator exiting).mp found').symm
  subst sameValidator
  rcases cases with ⟨started, rfl⟩ | ⟨notStarted', queued, exitEpoch, withdrawableEpoch, queue,
    summed, set⟩
  · exact absurd notStarted started
  · -- The queue reads no registrations, and the write of the validator changes none.
    have mapped := exitQueue_removeValidatorPqRegistration (config := config)
      (state := state) (index := index) exiting.effectiveBalance
    rw [queue] at mapped
    cases hq : exitEpochAndUpdateChurnAtFork config state exiting.effectiveBalance with
    | error err => rw [hq] at mapped; cases mapped
    | ok pair =>
      rw [hq] at mapped
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at mapped
      obtain ⟨queuedEq, -⟩ := mapped
      have kept : pair.1.validatorPqRegistrations = state.validatorPqRegistrations :=
        exitQueue_registrations hq
      have queuedRegs : queued.validatorPqRegistrations =
          fun heze => ⟨swapRemoveFirst (state.validatorPqRegistrations heze).data
            (·.validatorIndex == index)⟩ := by
        rw [queuedEq, removeValidatorPqRegistration, kept]
      rw [setValidator_registrations set, queuedRegs]

/-- At Heze the exit of a new compounding validator undoes its PQ registration.

Its deposit adds it with no registration, and its request, naming no target, appends one.

Its exit, run right after with no step between, brings back the registrations before the deposit.

The theorem assumes that every registration names a validator of the registry. -/
theorem pq_registration_deposit_lifecycle {config : Config} {checks : SignatureChecks}
    {state afterDeposit exited : BeaconState preset fork}
    (heze : .hegota ≤ fork ∧ fork < .pq)
    {deposit : PendingDeposit} {request : ValidatorPQRegistrationRequest} {index : ValidatorIndex}
    -- No validator has the key of the deposit.
    (fresh : state.validators.data.findIdx?
      (·.pubkey == depositRegistryKey fork deposit.pubkey) = none)
    -- The deposit has compounding credentials.
    (compound : isCompoundingWithdrawalCredential deposit.withdrawalCredentials = true)
    -- Its signature is valid.
    (sigOk : isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
      deposit.amount deposit.signature = .ok true)
    -- The request names the validator of the deposit.
    (named : request.validatorPubkey = depositRegistryKey fork deposit.pubkey)
    -- The address of the credentials sent the request.
    (address : credentialAddress deposit.withdrawalCredentials = request.sourceAddress)
    -- The request names no target.
    (target : consolidationTarget request.pqData = none)
    -- No registration holds the key of the request.
    (freshKey : (state.validatorPqRegistrations heze).data.any
      (fun r => pqKey r.pqData == pqKey request.pqData) = false)
    -- Every registration names a validator of the registry.
    (bound : ∀ r ∈ (state.validatorPqRegistrations heze).data,
      r.validatorIndex.toNat < state.validators.data.size)
    -- The size of the registry converts to `index`.
    (fits : ofNatChecked state.validators.data.size = .ok index)
    -- The deposit gives `afterDeposit`.
    (computedDeposit : applyPendingDeposit config checks state deposit = .ok afterDeposit)
    -- The exit of the new validator, after its registration, gives `exited`.
    (computedExit : initiateValidatorExit config
      { afterDeposit with validatorPqRegistrations := fun _ =>
          ⟨(afterDeposit.validatorPqRegistrations heze).data.push
            ⟨index, request.pqData, index, request.sweepThreshold, afterDeposit.slot⟩⟩ }
      index = .ok exited) :
    -- The deposit keeps the registrations.
    afterDeposit.validatorPqRegistrations = state.validatorPqRegistrations ∧
    -- The request appends the entry of the new validator.
    processValidatorPqRegistrationRequest afterDeposit heze request = .ok
      { afterDeposit with validatorPqRegistrations := fun _ =>
          ⟨(afterDeposit.validatorPqRegistrations heze).data.push
            ⟨index, request.pqData, index, request.sweepThreshold, afterDeposit.slot⟩⟩ } ∧
    -- The new validator joins at the end of the registry.
    index.toNat = state.validators.data.size ∧
    -- The exit brings back the registrations before the deposit.
    (exited.validatorPqRegistrations heze).data =
      (state.validatorPqRegistrations heze).data := by
  have early : fork < .pq := heze.2
  -- The compounding credentials differ from the BLS prefix, so the deposit is not dropped.
  have nonBls : deposit.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0] := by
    intro same
    have valued : deposit.withdrawalCredentials[0] = COMPOUNDING_WITHDRAWAL_PREFIX[0] :=
      beq_iff_eq.mp compound
    exact (by decide : COMPOUNDING_WITHDRAWAL_PREFIX[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
      (valued.symm.trans same)
  -- The deposit adds the validator and writes no registration.
  have added := applyPendingDeposit_of_new_compounding (config := config) (checks := checks)
    (state := state) (after := afterDeposit) (deposit := deposit) heze fresh nonBls sigOk
    computedDeposit
  have pushed := addValidatorToRegistry_validators_eq_push added
  have keptDeposit : afterDeposit.validatorPqRegistrations =
      state.validatorPqRegistrations := addValidatorToRegistry_registrations added
  have extrasNone : depositExtras config state deposit = DepositExtras.none :=
    depositExtras_of_lt_pq early deposit
  -- The deposited validator, as `addValidatorToRegistry` builds it.
  have pushedNone : afterDeposit.validators.data = state.validators.data.push
      (getValidatorFromDeposit preset fork deposit.pubkey deposit.withdrawalCredentials
        deposit.amount DepositExtras.none) := by
    rw [pushed, extrasNone]
  -- Its key is the request's key.
  have keyMatch : (getValidatorFromDeposit preset fork deposit.pubkey
      deposit.withdrawalCredentials deposit.amount DepositExtras.none).pubkey =
        request.validatorPubkey := by
    rw [getValidatorFromDeposit_pubkey]; exact named.symm
  -- No validator had the key, so the push puts the validator last.
  have hfresh : findValidatorByPubkey state request.validatorPubkey = none := by
    unfold findValidatorByPubkey
    rw [Array.findFinIdx?_eq_none_iff]
    intro x member
    rw [Array.findIdx?_eq_none_iff] at fresh
    rw [named]
    simpa using fresh x member
  have foundMap := findValidatorByPubkey_push (state := state) (after := afterDeposit)
    (validator := getValidatorFromDeposit preset fork deposit.pubkey deposit.withdrawalCredentials
      deposit.amount DepositExtras.none) pushedNone hfresh keyMatch
  -- The found position, whose index is the registry size the deposit assigned.
  have indexNat : index.toNat = state.validators.data.size := (ofNatChecked_ok_iff.mp fits).2
  cases hpos : findValidatorByPubkey afterDeposit request.validatorPubkey with
  | none => rw [hpos] at foundMap; simp at foundMap
  | some pos =>
    have posNat : pos.val = state.validators.data.size := by
      rw [hpos] at foundMap
      simpa using foundMap
    -- The guards of the registration request hold of the deposited validator.
    have exitEpoch : (getValidatorFromDeposit preset fork deposit.pubkey
        deposit.withdrawalCredentials deposit.amount DepositExtras.none).exitEpoch =
          FAR_FUTURE_EPOCH := rfl
    have execCred : hasExecutionWithdrawalCredential (getValidatorFromDeposit preset fork
        deposit.pubkey deposit.withdrawalCredentials deposit.amount DepositExtras.none) = true := by
      simp [getValidatorFromDeposit, hasExecutionWithdrawalCredential,
        hasCompoundingWithdrawalCredential, compound]
    have addr : credentialAddress (getValidatorFromDeposit preset fork deposit.pubkey
        deposit.withdrawalCredentials deposit.amount DepositExtras.none).withdrawalCredentials =
          request.sourceAddress := by
      simpa [getValidatorFromDeposit] using address
    have hv : afterDeposit.validators.data[index.toNat]? =
        some (getValidatorFromDeposit preset fork deposit.pubkey deposit.withdrawalCredentials
          deposit.amount DepositExtras.none) := by
      rw [pushedNone, indexNat, Array.getElem?_push_size]
    have absentAfter : (afterDeposit.validatorPqRegistrations heze).data.findFinIdx?
        (·.validatorIndex == index) = none := by
      apply findFinIdx?_validatorIndex_eq_none
      intro r member
      rw [keptDeposit] at member
      have held := bound r member
      omega
    have accepted := processValidatorPqRegistrationRequest_registrations_ok
      (state := afterDeposit) heze (request := request) (pos := pos) (index := index)
      (validator := getValidatorFromDeposit preset fork deposit.pubkey
        deposit.withdrawalCredentials deposit.amount DepositExtras.none)
      hpos hv (by rw [posNat]; exact fits) exitEpoch execCred addr target
      (by rw [keptDeposit]; exact freshKey) absentAfter
    refine ⟨keptDeposit, accepted, indexNat, ?_⟩
    -- The exit removes the entry that the registration appended.
    have foundExit : getValidator
        { afterDeposit with validatorPqRegistrations := fun _ =>
          ⟨(afterDeposit.validatorPqRegistrations heze).data.push
            ⟨index, request.pqData, index, request.sweepThreshold, afterDeposit.slot⟩⟩ }
        index = .ok (getValidatorFromDeposit preset fork deposit.pubkey
          deposit.withdrawalCredentials deposit.amount DepositExtras.none) := by
      unfold getValidator
      rw [pushedNone, indexNat, Array.getElem?_push_size]
    have removed := initiateValidatorExit_registrations foundExit exitEpoch computedExit
    rw [removed]
    simp only
    rw [keptDeposit]
    -- The appended entry is the only one of the validator, so its removal pops it.
    refine swapRemoveFirst_push (fun r member => ?_) (beq_self_eq_true index)
    rw [beq_eq_false_iff_ne]
    intro same
    have held := bound r member
    have valued : r.validatorIndex.toNat = index.toNat := by rw [same]
    omega

end EthLib.Consensus
