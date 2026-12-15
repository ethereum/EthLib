module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.ParentRequestsOrder
public import EthLib.Consensus.Proofs.Transition.PqRegistrationSuppression
import EthLib.Consensus.Proofs.Transition.PqRegistrationContracts

/-!
# Proofs: an exit earlier in a payload blocks a PQ registration later in it

At Heze the PQ registrations of a parent payload run after its other requests.

A validator whose exit starts during those requests has no PQ registration after them.

The same holds for the key of a builder whose exit a builder exit request starts.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- With a nonzero withdrawability delay, the validator of an exit step has started to exit.

This holds whether its exit started in the step or before it. -/
theorem initiateValidatorExit_exiting {index : ValidatorIndex}
    (delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    (computed : initiateValidatorExit config state index = .ok after) :
    ∃ validator, after.validators.data[index.toNat]? = some validator ∧
      validator.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨validator, found, ⟨started, rfl⟩ | ⟨open_, -⟩⟩ := initiateValidatorExit_ok computed
  · exact ⟨validator, getValidator_eq_ok_iff.mp found, started⟩
  obtain ⟨exited, read, withdrawable⟩ :=
    initiateValidatorExit_withdrawableEpoch found open_ computed
  refine ⟨exited, getValidator_eq_ok_iff.mp read, fun far => ?_⟩
  have positive : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≠ 0 := fun zero =>
    delay (UInt64.toNat_inj.mp (by simpa using zero))
  have largest : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by
    unfold FAR_FUTURE_EPOCH
    rw [UInt64.toNat_ofNat']
  -- The withdrawable epoch fits in 64 bits, so the exit epoch is below the largest epoch.
  have fits := exited.withdrawableEpoch.toNat_lt
  rw [far, largest] at withdrawable
  omega

/-- An element left by a removal was in the list before it. -/
private theorem mem_of_mem_swapRemoveFirst {α : Type} {xs : Array α} {test : α → Bool} {x : α}
    (member : x ∈ swapRemoveFirst xs test) : x ∈ xs :=
  Array.mem_def.mpr (List.mem_of_mem_eraseP
    ((swapRemoveFirst_perm xs test).mem_iff.mp (Array.mem_def.mp member)))

/-- The PQ registrations hold distinct keys and owners, and a validator is present at an index.

It has not started to exit, or no PQ registration names it. -/
private def ExitBlocked (heze : .hegota ≤ fork ∧ fork < .pq) (index : ValidatorIndex)
    (s : BeaconState preset fork) : Prop :=
  PqRegistrationsDistinct s heze ∧ ∃ validator, s.validators.data[index.toNat]? = some validator ∧
    (validator.exitEpoch = FAR_FUTURE_EPOCH ∨
      ∀ r ∈ (s.validatorPqRegistrations heze).data, r.validatorIndex ≠ index)

/-- A step that keeps the exit epoch at the index, and only drops registrations, keeps it. -/
private theorem ExitBlocked.of_kept {heze : .hegota ≤ fork ∧ fork < .pq} {index : ValidatorIndex}
    {s t : BeaconState preset fork} (held : ExitBlocked heze index s)
    (distinct : PqRegistrationsDistinct t heze)
    (read : ∀ validator, s.validators.data[index.toNat]? = some validator →
      ∃ kept, t.validators.data[index.toNat]? = some kept ∧ kept.exitEpoch = validator.exitEpoch)
    (fewer : ∀ r ∈ (t.validatorPqRegistrations heze).data,
      r ∈ (s.validatorPqRegistrations heze).data) :
    ExitBlocked heze index t := by
  obtain ⟨-, validator, found, blocked⟩ := held
  obtain ⟨kept, found', same⟩ := read validator found
  refine ⟨distinct, kept, found', ?_⟩
  rw [same]
  exact blocked.imp_right fun none r member => none r (fewer r member)

/-- An exit step keeps it: the exiting validator loses its registration. -/
private theorem ExitBlocked.initiateValidatorExit {heze : .hegota ≤ fork ∧ fork < .pq}
    {index other : ValidatorIndex} {s t : BeaconState preset fork}
    (held : ExitBlocked heze index s) (distinct : PqRegistrationsDistinct t heze)
    (computed : initiateValidatorExit config s other = .ok t) : ExitBlocked heze index t := by
  obtain ⟨validator, -, ⟨-, rfl⟩ | ⟨-, queued, exitEpoch, withdrawableEpoch, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact held
  have validators := (exitQueue_validators_removed queue).1
  obtain ⟨left, earliest, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
  have owned := held.1.2.1
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  by_cases same : other = index
  · -- The exiting validator is the one at the index, and its registration goes.
    subst same
    refine ⟨distinct, _, getValidator_eq_ok_iff.mp
      (getValidator_putValidator_self inside _), .inr fun r member => ?_⟩
    exact ne_of_mem_swapRemoveFirst owned member
  · refine held.of_kept distinct (fun found_ found => ⟨found_, ?_, rfl⟩)
      (fun r member => mem_of_mem_swapRemoveFirst member)
    rw [← getValidator_eq_ok_iff, getValidator_putValidator_of_ne inside (Ne.symm same)]
    exact (getValidator_of_validators_eq validators index).trans (getValidator_eq_ok_iff.mpr found)

/-- A partial withdrawal keeps the PQ registrations of validators. -/
private theorem requestPartialWithdrawal_validatorPqRegistrations {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {validator : Validator}
    {amount owed : Gwei}
    (computed : requestPartialWithdrawal config s electra index validator amount owed = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
    at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    rfl
  · cases computed
    rfl

/-- A switch to compounding credentials keeps it: it writes no exit epoch and no registration. -/
private theorem ExitBlocked.switchToCompoundingValidator {heze : .hegota ≤ fork ∧ fork < .pq}
    {index other : ValidatorIndex} {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    (held : ExitBlocked heze index s) (distinct : PqRegistrationsDistinct t heze)
    (computed : switchToCompoundingValidator s electra other = .ok t) :
    ExitBlocked heze index t := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  obtain ⟨writes, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
  obtain ⟨_, switched⟩ := setValidator_ok run.switchedOk
  have registrations : run.queued.validatorPqRegistrations = s.validatorPqRegistrations := by
    rw [queued, switched]
    rfl
  have validators := queueExcessActiveBalance_validators run.queuedOk
  refine held.of_kept distinct (fun validator found => ?_)
    (fun r member => by rwa [registrations] at member)
  rw [← getValidator_eq_ok_iff] at found
  by_cases same : other = index
  · -- The validator at the index keeps its record, with new credentials.
    subst same
    have read := run.validatorOk
    rw [found] at read
    cases read
    refine ⟨{ run.validator with
      withdrawalCredentials :=
        run.validator.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] },
      getValidator_eq_ok_iff.mp ?_, rfl⟩
    rw [getValidator_of_validators_eq validators]
    exact getValidator_setValidator_self run.switchedOk
  · refine ⟨validator, getValidator_eq_ok_iff.mp ?_, rfl⟩
    rw [getValidator_of_validators_eq validators,
      getValidator_setValidator_of_ne run.switchedOk (Ne.symm same)]
    exact found

/-- Queueing a consolidation keeps it: the source loses its registration. -/
private theorem ExitBlocked.queueConsolidation {heze : .hegota ≤ fork ∧ fork < .pq}
    {index sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    (held : ExitBlocked heze index s) (distinct : PqRegistrationsDistinct t heze)
    (computed : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    ExitBlocked heze index t := by
  by_cases same : sourceIndex = index
  · subst same
    obtain ⟨_, _, -, found⟩ := queueConsolidation_source computed
    exact ⟨distinct, _, found, .inr (queueConsolidation_unregistered held.1.2.1 computed)⟩
  · have registrations := queueConsolidation_validatorPqRegistrations computed
    refine held.of_kept distinct (fun validator found => ⟨validator, ?_, rfl⟩)
      (fun r member => by
        rw [registrations] at member
        exact mem_of_mem_swapRemoveFirst member)
    obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
    rw [← getValidator_eq_ok_iff] at found ⊢
    -- Only the source is written, on a state that has the registry of the state before.
    rw [getValidator_of_validators_eq (after := run.result) (state := run.written) rfl,
      getValidator_setValidator_of_ne run.writtenOk (Ne.symm same),
      getValidator_of_validators_eq (after := run.churn.result.1) (state := s) rfl]
    exact found

/-- A deposit request keeps it. -/
private theorem ExitBlocked.processDepositRequest {heze : .hegota ≤ fork ∧ fork < .pq}
    {index : ValidatorIndex} {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : DepositRequest} (held : ExitBlocked heze index s)
    (computed : processDepositRequest s electra request = .ok t) :
    ExitBlocked heze index t := by
  obtain ⟨-, -, -, _, _, _, rfl⟩ := processDepositRequest_ok computed
  exact held

/-- A withdrawal request keeps it. -/
private theorem ExitBlocked.processWithdrawalRequest {heze : .hegota ≤ fork ∧ fork < .pq}
    {index : ValidatorIndex} {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : WithdrawalRequest} (held : ExitBlocked heze index s)
    (computed : processWithdrawalRequest config s electra request = .ok t) :
    ExitBlocked heze index t := by
  have distinct := (frame_processWithdrawalRequest computed).pqRegistrationsDistinct heze held.1
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, -, exited⟩ | ⟨_, _, _, -, withdrawn⟩
  · exact held
  · exact held.initiateValidatorExit distinct exited
  · -- A partial withdrawal writes neither the registry nor the registrations.
    have validators := (requestPartialWithdrawal_kept withdrawn).1
    have registrations := requestPartialWithdrawal_validatorPqRegistrations withdrawn
    exact held.of_kept distinct (fun validator found => ⟨validator, by rwa [validators], rfl⟩)
      (fun r member => by rwa [registrations] at member)

/-- A consolidation request keeps it. -/
private theorem ExitBlocked.processConsolidationRequest {heze : .hegota ≤ fork ∧ fork < .pq}
    {index : ValidatorIndex} {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} (held : ExitBlocked heze index s)
    (computed : processConsolidationRequest config s electra request = .ok t) :
    ExitBlocked heze index t := by
  have distinct :=
    (frame_processConsolidationRequest computed).pqRegistrationsDistinct heze held.1
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, -, switched⟩ | ⟨_, _, _, _, -, queued⟩
  · exact held
  · exact held.switchToCompoundingValidator distinct switched
  · exact held.queueConsolidation distinct queued

/-- A builder deposit request keeps it. -/
private theorem ExitBlocked.processBuilderDepositRequest {heze : .hegota ≤ fork ∧ fork < .pq}
    {index : ValidatorIndex} {s t : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest} (held : ExitBlocked heze index s)
    (computed : processBuilderDepositRequest config checks s gloas request = .ok t) :
    ExitBlocked heze index t := by
  obtain ⟨_, _, rfl⟩ := processBuilderDepositRequest_eq computed
  exact held

/-- A builder exit request keeps it. -/
private theorem ExitBlocked.processBuilderExitRequest {heze : .hegota ≤ fork ∧ fork < .pq}
    {index : ValidatorIndex} {s t : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest} (held : ExitBlocked heze index s)
    (computed : processBuilderExitRequest config s gloas request = .ok t) :
    ExitBlocked heze index t := by
  have distinct := (frame_processBuilderExitRequest computed).pqRegistrationsDistinct heze held.1
  obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders computed
  exact held.of_kept distinct (fun validator found => ⟨validator, found, rfl⟩) (fun _ => id)

/-- A fold whose every step keeps it keeps it. -/
private theorem ExitBlocked.foldlM {heze : .hegota ≤ fork ∧ fork < .pq} {index : ValidatorIndex}
    {α : Type}
    {step : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork)}
    (keeps : ∀ s x t, ExitBlocked heze index s → step s x = .ok t → ExitBlocked heze index t)
    {items : Array α} {s t : BeaconState preset fork} (held : ExitBlocked heze index s)
    (computed : items.foldlM step s = .ok t) : ExitBlocked heze index t := by
  rw [← Array.foldlM_toList] at computed
  exact foldlM_ok_invariant _ (fun s x t before ok => keeps s x t before ok) held computed

/-- Take a validator that has not started to exit before the requests of a payload.

If it has started to exit after them, no PQ registration names it after them.

Assume the PQ registrations before the payload hold distinct keys and owners. -/
theorem processParentRequests_exit_unregistered {heze : .hegota ≤ fork ∧ fork < .pq}
    {gloas : .glamsterdam ≤ fork} {requests : ExecutionRequests preset fork}
    {index : ValidatorIndex} {validator exited : Validator}
    (distinct : PqRegistrationsDistinct state heze)
    (found : state.validators.data[index.toNat]? = some validator)
    (open_ : validator.exitEpoch = FAR_FUTURE_EPOCH)
    (computed : processParentRequests config checks state gloas requests = .ok after)
    (foundAfter : after.validators.data[index.toNat]? = some exited)
    (exiting : exited.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ r ∈ (after.validatorPqRegistrations heze).data, r.validatorIndex ≠ index := by
  obtain ⟨deposited, withdrawn, consolidated, builderDeposited, exitedState, registered,
    preregistered, deposits, withdrawals, consolidations, builderDeposits, builderExits,
    registrations, preregistrations, exits⟩ := processParentRequests_eq_ok_iff.mp computed
  -- Before PQ no preregistration and no voluntary exit runs.
  rw [processParentPreregistrations_of_lt_pq heze.2] at preregistrations
  cases preregistrations
  rw [processParentVoluntaryExits_of_lt_pq heze.2] at exits
  cases exits
  -- Each list before the PQ registrations keeps the validator open or unregistered.
  have start : ExitBlocked heze index state := ⟨distinct, validator, found, .inl open_⟩
  obtain ⟨-, before, foundBefore, blocked⟩ :=
    ((((start.foldlM (fun _ _ _ held ok => held.processDepositRequest ok) deposits).foldlM
      (fun _ _ _ held ok => held.processWithdrawalRequest ok) withdrawals).foldlM
      (fun _ _ _ held ok => held.processConsolidationRequest ok) consolidations).foldlM
      (fun _ _ _ held ok => held.processBuilderDepositRequest ok) builderDeposits).foldlM
      (fun _ _ _ held ok => held.processBuilderExitRequest ok) builderExits
  -- The PQ registrations keep the registry.
  have same : after.validators = exitedState.validators := by
    obtain ⟨_, _, rfl⟩ := processParentPqRegistrations_eq registrations
    rfl
  rw [same, foundBefore] at foundAfter
  cases foundAfter
  rcases blocked with far | unregistered
  · exact absurd far exiting
  · exact processParentPqRegistrations_unregistered foundBefore exiting unregistered registrations

/-- The first position of a key reads only the keys of the builders. -/
private theorem findBuilderByPubkey_val {s : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {pubkey : Cryptography.Bls.BLSPubkey} :
    (findBuilderByPubkey s gloas pubkey).map Fin.val =
      ((s.builders gloas).data.map (·.pubkey)).findIdx? (· == pubkey) := by
  rw [Array.findIdx?_map, Array.findIdx?_eq_map_findFinIdx?_val]
  rfl

/-- A builder PQ registration request keeps a key unregistered.

The first builder with the key has started to exit. -/
private theorem processBuilderPqRegistrationRequest_unregistered
    {heze : .hegota ≤ fork ∧ fork < .pq} {gloas : .glamsterdam ≤ fork}
    {request : BuilderPQRegistrationRequest} {s u v : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {position : Nat} {builder : Builder}
    (firstAt : (findBuilderByPubkey s gloas pubkey).map Fin.val = some position)
    (at_ : (s.builders gloas).data[position]? = some builder)
    (exiting : builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH)
    (same : u.builders = s.builders)
    (unregistered : ∀ r ∈ (u.builderPqRegistrations heze).data, r.builderPubkey ≠ pubkey)
    (computed : processBuilderPqRegistrationRequest u heze request = .ok v) :
    v.builders = s.builders ∧
      ∀ r ∈ (v.builderPqRegistrations heze).data, r.builderPubkey ≠ pubkey := by
  by_cases named : request.builderPubkey = pubkey
  · -- The request names the key, whose first builder has started to exit: nothing changes.
    have unchanged : v = u := by
      obtain ⟨none_, some_⟩ := processBuilderPqRegistrationRequest_eq_ok_iff.mp computed
      cases found : findBuilderByPubkey u (Nat.le_trans (by decide) heze.1)
        request.builderPubkey with
      | none => exact none_ found
      | some found_ =>
        refine (some_ found_ found).2.2 fun counts => exiting ?_
        have located : (findBuilderByPubkey s gloas pubkey).map Fin.val = some found_.val := by
          rw [findBuilderByPubkey_val, ← same, ← findBuilderByPubkey_val, ← named, found]
          rfl
        rw [firstAt] at located
        cases located
        have read : (s.builders gloas).data[found_.val]? =
            some (u.builders (Nat.le_trans (by decide) heze.1)).data[found_] := by
          rw [← same]
          exact Array.getElem?_eq_getElem found_.isLt
        rw [at_] at read
        cases read
        exact counts.1
    subst unchanged
    exact ⟨same, unregistered⟩
  · have fresh := (processBuilderPqRegistrationRequest_provenance computed).1
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq computed
    refine ⟨same, fun r member => ?_⟩
    rcases fresh r member with old | rfl
    · exact unregistered r old
    · exact named

/-- The PQ registration requests of a payload keep a key unregistered.

The first builder with the key has started to exit. -/
private theorem processParentPqRegistrations_builderUnregistered
    {heze : .hegota ≤ fork ∧ fork < .pq} {gloas : .glamsterdam ≤ fork}
    {requests : ExecutionRequests preset fork} {s t : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {position : Nat} {builder : Builder}
    (firstAt : (findBuilderByPubkey s gloas pubkey).map Fin.val = some position)
    (at_ : (s.builders gloas).data[position]? = some builder)
    (exiting : builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH)
    (unregistered : ∀ r ∈ (s.builderPqRegistrations heze).data, r.builderPubkey ≠ pubkey)
    (computed : processParentPqRegistrations s requests = .ok t) :
    ∀ r ∈ (t.builderPqRegistrations heze).data, r.builderPubkey ≠ pubkey := by
  unfold processParentPqRegistrations at computed
  simp only [heze, and_self, ↓reduceDIte] at computed
  obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  -- The validator requests write only the validator registrations.
  have kept : middle.builders = s.builders ∧
      middle.builderPqRegistrations = s.builderPqRegistrations :=
    foldlM_ok_invariant
      (fun u => u.builders = s.builders ∧ u.builderPqRegistrations = s.builderPqRegistrations)
      (fun _ _ _ held step => by
        obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq step
        exact held)
      ⟨rfl, rfl⟩ validators
  have held : middle.builders = s.builders ∧
      ∀ r ∈ (middle.builderPqRegistrations heze).data, r.builderPubkey ≠ pubkey :=
    ⟨kept.1, by rw [kept.2]; exact unregistered⟩
  exact (foldlM_ok_invariant
    (fun u => u.builders = s.builders ∧
      ∀ r ∈ (u.builderPqRegistrations heze).data, r.builderPubkey ≠ pubkey)
    (fun _ _ _ held step =>
      processBuilderPqRegistrationRequest_unregistered firstAt at_ exiting held.1 held.2 step)
    held builders).2

/-- The PQ registrations hold distinct keys and owners, and the builders keep their keys.

The builder at a position has not started to exit, or no PQ registration has a key. -/
private def BuilderExitBlocked (heze : .hegota ≤ fork ∧ fork < .pq) (gloas : .glamsterdam ≤ fork)
    (keys : Array Cryptography.Bls.BLSPubkey) (position : Nat)
    (pubkey : Cryptography.Bls.BLSPubkey) (s : BeaconState preset fork) : Prop :=
  PqRegistrationsDistinct s heze ∧ (s.builders gloas).data.map (·.pubkey) = keys ∧
    ∀ builder, (s.builders gloas).data[position]? = some builder →
      builder.withdrawableEpoch = FAR_FUTURE_EPOCH ∨
        ∀ r ∈ (s.builderPqRegistrations heze).data, r.builderPubkey ≠ pubkey

/-- A builder exit request keeps it, when the builder at the position has the key. -/
private theorem BuilderExitBlocked.processBuilderExitRequest
    {heze : .hegota ≤ fork ∧ fork < .pq} {gloas : .glamsterdam ≤ fork}
    {keys : Array Cryptography.Bls.BLSPubkey} {position : Nat}
    {pubkey : Cryptography.Bls.BLSPubkey} {s t : BeaconState preset fork}
    {request : BuilderExitRequest} (key : keys[position]? = some pubkey)
    (held : BuilderExitBlocked heze gloas keys position pubkey s)
    (computed : processBuilderExitRequest config s gloas request = .ok t) :
    BuilderExitBlocked heze gloas keys position pubkey t := by
  have distinct := (frame_processBuilderExitRequest computed).pqRegistrationsDistinct heze held.1
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, -, -, -, -, exited⟩
  · exact held
  obtain ⟨inside, -, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp exited
  obtain ⟨owned, pubkeys, blocked⟩ := held
  refine ⟨distinct, ?_, fun builder found => ?_⟩
  · -- The exit writes the withdrawable epoch, not the key.
    rw [← pubkeys]
    ext i inside₁ inside₂
    · simp [BeaconState.putBuilder]
    · simp only [BeaconState.putBuilder, Array.getElem_map, Array.getElem_set]
      split <;> simp_all
  · simp only [BeaconState.putBuilder] at found
    by_cases same : (Fin.val ‹Fin _›).toUInt64.toNat = position
    · -- The exiting builder has the key, and its registration goes.
      have named : ((s.builders gloas).data.map (·.pubkey))[(Fin.val ‹Fin _›).toUInt64.toNat]? =
          some pubkey := by
        rw [pubkeys, same]
        exact key
      rw [Array.getElem?_map, Array.getElem?_eq_getElem inside, Option.map_some,
        Option.some.injEq] at named
      refine .inr fun r member => ?_
      rw [← named]
      exact ne_of_mem_swapRemoveFirst owned.2.2.2 member
    · rw [Array.getElem?_set_ne _ same] at found
      exact (blocked builder found).imp_right
        fun none r member => none r (mem_of_mem_swapRemoveFirst member)

/-- Take the builder exit requests of a payload, then its PQ registration requests.

Take the first builder with a key, which has not started to exit before the exit requests.

If it has started to exit after the registrations, no PQ registration has the key.

Assume the PQ registrations before the exit requests hold distinct keys and owners. -/
theorem builderExits_unregistered {heze : .hegota ≤ fork ∧ fork < .pq}
    {gloas : .glamsterdam ≤ fork} {requests : ExecutionRequests preset fork}
    {exited : BeaconState preset fork} {pubkey : Cryptography.Bls.BLSPubkey}
    {position : Fin (state.builders gloas).data.size} {builder : Builder}
    (distinct : PqRegistrationsDistinct state heze)
    (first : findBuilderByPubkey state gloas pubkey = some position)
    (open_ : (state.builders gloas).data[position].withdrawableEpoch = FAR_FUTURE_EPOCH)
    (exits : (requests.builderExits gloas).data.foldlM (processBuilderExitRequest config · gloas ·)
      state = .ok exited)
    (registered : processParentPqRegistrations exited requests = .ok after)
    (foundAfter : (after.builders gloas).data[position.val]? = some builder)
    (exiting : builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ r ∈ (after.builderPqRegistrations heze).data, r.builderPubkey ≠ pubkey := by
  -- The builder at the position has the key.
  have key : ((state.builders gloas).data.map (·.pubkey))[position.val]? = some pubkey := by
    rw [Array.getElem?_map, Array.getElem?_eq_getElem position.isLt, Option.map_some]
    exact congrArg some (beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp first).1)
  have start : BuilderExitBlocked heze gloas _ position.val pubkey state :=
    ⟨distinct, rfl, fun _ found => by
      rw [Array.getElem?_eq_getElem position.isLt] at found
      cases found
      exact .inl open_⟩
  -- Each exit request keeps the builder open, or its key unregistered.
  rw [← Array.foldlM_toList] at exits
  obtain ⟨-, pubkeys, blocked⟩ := foldlM_ok_invariant _
    (fun _ _ _ held ok => BuilderExitBlocked.processBuilderExitRequest key held ok) start exits
  -- The PQ registrations keep the registry of builders.
  have same : after.builders = exited.builders := by
    obtain ⟨_, _, rfl⟩ := processParentPqRegistrations_eq registered
    rfl
  rw [same] at foundAfter
  rcases blocked builder foundAfter with far | unregistered
  · exact absurd far exiting
  -- The key still finds the builder at the position first.
  have firstAt : (findBuilderByPubkey exited gloas pubkey).map Fin.val = some position.val := by
    rw [findBuilderByPubkey_val, pubkeys, ← findBuilderByPubkey_val, first]
    rfl
  exact processParentPqRegistrations_builderUnregistered firstAt foundAfter exiting unregistered
    registered

end EthLib.Consensus
