module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.PqRegistrationSuppression
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.PqRegistrationContracts

/-!
# Proofs: each PQ registration names a validator or a builder that has not started to exit

At Heze a PQ registration counts only for an owner that has not started to exit.

This module states that property of a state and shows that each step which writes it keeps it.

A builder deposit keeps it when the current epoch is below the far future.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- From Heze, each PQ registration names a validator or a builder that has not started to exit.

The registrations also hold distinct keys and owners. -/
structure PqRegistrationsLive (state : BeaconState preset fork) : Prop where
  -- A validator registration names a validator of the registry with the far future as exit epoch.
  validators : ∀ (heze : .hegota ≤ fork ∧ fork < .pq),
    ∀ r ∈ (state.validatorPqRegistrations heze).data, ∃ validator,
      state.validators.data[r.validatorIndex.toNat]? = some validator ∧
        validator.exitEpoch = FAR_FUTURE_EPOCH
  -- A builder registration has a key whose first builder has the far future as withdrawable epoch.
  builders : ∀ (heze : .hegota ≤ fork ∧ fork < .pq),
    ∀ r ∈ (state.builderPqRegistrations heze).data,
      ∃ position : Fin (state.builders (Nat.le_trans (by decide) heze.1)).data.size,
      findBuilderByPubkey state (Nat.le_trans (by decide) heze.1) r.builderPubkey =
          some position ∧
        (state.builders (Nat.le_trans (by decide) heze.1)).data[position].withdrawableEpoch =
          FAR_FUTURE_EPOCH
  -- Each step keeps distinct PQ keys, owners, builder PQ data and builder keys.
  --
  -- A removal needs them, since it drops only the first match.
  distinct : ∀ heze, PqRegistrationsDistinct state heze

/-! ## The first builder with a key -/

/-- The builder at a position holds a key and has not started to exit.

No builder before it holds that key. -/
private def FirstLiveAt (builders : Array Builder) (key : Cryptography.Bls.BLSPubkey)
    (position : Nat) : Prop :=
  ∃ inside : position < builders.size, builders[position].pubkey = key ∧
    builders[position].withdrawableEpoch = FAR_FUTURE_EPOCH ∧
    ∀ (earlier : Nat) (fits : earlier < builders.size), earlier < position →
      builders[earlier].pubkey ≠ key

/-- The first builder with a key has not started to exit, stated by positions. -/
private theorem firstLive_iff {builders : Array Builder} {key : Cryptography.Bls.BLSPubkey} :
    (∃ position : Fin builders.size, builders.findFinIdx? (·.pubkey == key) = some position ∧
      builders[position].withdrawableEpoch = FAR_FUTURE_EPOCH) ↔
      ∃ position, FirstLiveAt builders key position := by
  constructor
  · rintro ⟨position, found, far⟩
    obtain ⟨hit, before⟩ := Array.findFinIdx?_eq_some_iff.mp found
    exact ⟨position, position.isLt, beq_iff_eq.mp hit, far, fun earlier fits lt same =>
      before ⟨earlier, fits⟩ lt (beq_iff_eq.mpr same)⟩
  · rintro ⟨position, inside, hit, far, before⟩
    refine ⟨⟨position, inside⟩, Array.findFinIdx?_eq_some_iff.mpr
      ⟨beq_iff_eq.mpr hit, fun earlier lt same => ?_⟩, far⟩
    exact before earlier earlier.isLt lt (beq_iff_eq.mp same)

/-- A write that keeps the first builder with a key keeps it alive.

A builder written before it must hold another key, and one written at it keeps the key alive. -/
private theorem FirstLiveAt.set {builders : Array Builder} {key : Cryptography.Bls.BLSPubkey}
    {position index : Nat} (live : FirstLiveAt builders key position)
    (inside : index < builders.size) {builder : Builder}
    (before : index < position → builder.pubkey ≠ key)
    (same : index = position →
      builder.pubkey = key ∧ builder.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    FirstLiveAt (builders.set index builder inside) key position := by
  obtain ⟨fits, hit, far, prior⟩ := live
  refine ⟨by simpa using fits, ?_, ?_, fun earlier small lt => ?_⟩
  · rw [Array.getElem_set]
    split
    · exact (same ‹_›).1
    · exact hit
  · rw [Array.getElem_set]
    split
    · exact (same ‹_›).2
    · exact far
  · rw [Array.getElem_set]
    split
    · rename_i written
      subst written
      exact before lt
    · exact prior earlier (by simpa using small) lt

/-- A builder appended after the first builder with a key keeps it alive. -/
private theorem FirstLiveAt.push {builders : Array Builder} {key : Cryptography.Bls.BLSPubkey}
    {position : Nat} (live : FirstLiveAt builders key position) (builder : Builder) :
    FirstLiveAt (builders.push builder) key position := by
  obtain ⟨fits, hit, far, prior⟩ := live
  refine ⟨by simp; omega, ?_, ?_, fun earlier small lt => ?_⟩
  · rw [Array.getElem_push, dite_eq_left fits]
    exact hit
  · rw [Array.getElem_push, dite_eq_left fits]
    exact far
  · rw [Array.getElem_push, dite_eq_left (Nat.lt_trans lt fits)]
    exact prior earlier _ lt

/-- A write that keeps the key of a builder, and keeps it alive if it was, keeps each key alive. -/
private theorem FirstLiveAt.set_of_keeps {builders : Array Builder}
    {key : Cryptography.Bls.BLSPubkey} {position index : Nat}
    (live : FirstLiveAt builders key position) (inside : index < builders.size)
    {builder : Builder} (pubkey : builder.pubkey = builders[index].pubkey)
    (far : builders[index].withdrawableEpoch = FAR_FUTURE_EPOCH →
      builder.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    FirstLiveAt (builders.set index builder inside) key position := by
  refine live.set inside (fun lt => pubkey ▸ live.2.2.2 index inside lt) fun same => ?_
  subst same
  exact ⟨pubkey.trans live.2.1, far live.2.2.1⟩

namespace PqRegistrationsLive

/-- The property, with the first builder of each registered key stated by positions. -/
private theorem mk' {state : BeaconState preset fork}
    (validators : ∀ (heze : .hegota ≤ fork ∧ fork < .pq),
      ∀ r ∈ (state.validatorPqRegistrations heze).data, ∃ validator,
        state.validators.data[r.validatorIndex.toNat]? = some validator ∧
          validator.exitEpoch = FAR_FUTURE_EPOCH)
    (builders : ∀ (heze : .hegota ≤ fork ∧ fork < .pq) (gloas : .glamsterdam ≤ fork),
      ∀ r ∈ (state.builderPqRegistrations heze).data, ∃ position,
        FirstLiveAt (state.builders gloas).data r.builderPubkey position)
    (distinct : ∀ heze, PqRegistrationsDistinct state heze) : PqRegistrationsLive state :=
  ⟨validators, fun heze r member => firstLive_iff.mpr (builders heze _ r member), distinct⟩

/-- The first builder of each registered key, stated by positions. -/
private theorem builders' {state : BeaconState preset fork} (live : PqRegistrationsLive state)
    (heze : .hegota ≤ fork ∧ fork < .pq) (gloas : .glamsterdam ≤ fork) :
    ∀ r ∈ (state.builderPqRegistrations heze).data, ∃ position,
      FirstLiveAt (state.builders gloas).data r.builderPubkey position :=
  fun r member => firstLive_iff.mp (live.builders heze r member)

end PqRegistrationsLive

namespace PqRegistrationsLive

/-- Outside Heze a state has no PQ registrations, so the property holds. -/
theorem of_not_heze (outside : ¬(.hegota ≤ fork ∧ fork < .pq)) : PqRegistrationsLive state :=
  ⟨fun heze => absurd heze outside, fun heze => absurd heze outside,
    fun heze => absurd heze outside⟩

/-- Each validator registration names a position of the registry. -/
theorem validatorIndex_lt (live : PqRegistrationsLive state) {heze : .hegota ≤ fork ∧ fork < .pq}
    {r : ValidatorPQRegistration} (member : r ∈ (state.validatorPqRegistrations heze).data) :
    r.validatorIndex.toNat < state.validators.data.size := by
  obtain ⟨_, found, -⟩ := live.validators heze r member
  exact (Array.getElem?_eq_some_iff.mp found).1

/-- A validator that has started to exit holds no PQ registration. -/
theorem unregistered_of_exiting (live : PqRegistrationsLive state)
    {heze : .hegota ≤ fork ∧ fork < .pq} {index : ValidatorIndex} {validator : Validator}
    (found : state.validators.data[index.toNat]? = some validator)
    (exiting : validator.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ r ∈ (state.validatorPqRegistrations heze).data, r.validatorIndex ≠ index := by
  intro r member same
  obtain ⟨other, at_, far⟩ := live.validators heze r member
  rw [same, found, Option.some.injEq] at at_
  subst at_
  exact exiting far

/-- When the first builder with a key has started to exit, the key holds no PQ registration. -/
theorem unregistered_of_builder_exiting (live : PqRegistrationsLive state)
    {heze : .hegota ≤ fork ∧ fork < .pq} {pubkey : Cryptography.Bls.BLSPubkey}
    {position : Fin (state.builders (Nat.le_trans (by decide) heze.1)).data.size}
    (first : findBuilderByPubkey state (Nat.le_trans (by decide) heze.1) pubkey = some position)
    (exiting : (state.builders (Nat.le_trans (by decide) heze.1)).data[position].withdrawableEpoch ≠
      FAR_FUTURE_EPOCH) :
    ∀ r ∈ (state.builderPqRegistrations heze).data, r.builderPubkey ≠ pubkey := by
  intro r member same
  obtain ⟨other, at_, far⟩ := live.builders heze r member
  rw [same, first, Option.some.injEq] at at_
  subst at_
  exact exiting far

/-- A step keeps the property when it keeps the registrations and the builders.

Each validator that has not started to exit keeps its position and its exit epoch. -/
theorem of_kept (live : PqRegistrationsLive state)
    (validatorRegistrations : after.validatorPqRegistrations = state.validatorPqRegistrations)
    (builderRegistrations : after.builderPqRegistrations = state.builderPqRegistrations)
    (builders : after.builders = state.builders)
    (kept : ∀ (position : Nat) (validator : Validator),
      state.validators.data[position]? = some validator →
        validator.exitEpoch = FAR_FUTURE_EPOCH →
        ∃ later, after.validators.data[position]? = some later ∧
          later.exitEpoch = FAR_FUTURE_EPOCH) :
    PqRegistrationsLive after := by
  refine mk' (fun heze r member => ?_) (fun heze gloas r member => ?_) (fun heze => ?_)
  · rw [validatorRegistrations] at member
    obtain ⟨validator, found, far⟩ := live.validators heze r member
    exact kept _ validator found far
  · rw [builderRegistrations] at member
    rw [builders]
    exact live.builders' heze gloas r member
  · unfold PqRegistrationsDistinct
    rw [validatorRegistrations, builderRegistrations]
    exact live.distinct heze

/-- A step that keeps the registry, the builders and the registrations keeps the property. -/
private theorem of_validators_eq (live : PqRegistrationsLive state)
    (validators : after.validators = state.validators)
    (validatorRegistrations : after.validatorPqRegistrations = state.validatorPqRegistrations)
    (builderRegistrations : after.builderPqRegistrations = state.builderPqRegistrations)
    (builders : after.builders = state.builders) : PqRegistrationsLive after :=
  live.of_kept validatorRegistrations builderRegistrations builders fun _ validator found far =>
    ⟨validator, validators ▸ found, far⟩

/-- A write of a balance keeps the property. -/
private theorem of_setBalance (live : PqRegistrationsLive state) {index : ValidatorIndex}
    {balance : Gwei} (set : state.setBalance index balance = .ok after) :
    PqRegistrationsLive after := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact live.of_validators_eq rfl rfl rfl rfl

/-- A step keeps the property when it drops the registration of one validator.

The registry must not shrink, and each other validator without an exit must keep its exit epoch.
-/
private theorem of_removed (live : PqRegistrationsLive state) {index : ValidatorIndex}
    (validatorRegistrations : after.validatorPqRegistrations = fun heze =>
      ⟨swapRemoveFirst (state.validatorPqRegistrations heze).data (·.validatorIndex == index)⟩)
    (builderRegistrations : after.builderPqRegistrations = state.builderPqRegistrations)
    (builders : after.builders = state.builders)
    (kept : ∀ (position : Nat) (validator : Validator), position ≠ index.toNat →
      state.validators.data[position]? = some validator →
        validator.exitEpoch = FAR_FUTURE_EPOCH →
        ∃ later, after.validators.data[position]? = some later ∧
          later.exitEpoch = FAR_FUTURE_EPOCH) :
    PqRegistrationsLive after := by
  refine mk' (fun heze r member => ?_) (fun heze gloas r member => ?_) (fun heze => ?_)
  · rw [validatorRegistrations] at member
    -- No registration of the validator is left, since the owners are distinct.
    have other : r.validatorIndex ≠ index :=
      ne_of_mem_swapRemoveFirst (key := fun r : ValidatorPQRegistration => r.validatorIndex)
        (live.distinct heze).2.1 member
    have old : r ∈ (state.validatorPqRegistrations heze).data :=
      Array.mem_def.mpr (List.mem_of_mem_eraseP
        ((swapRemoveFirst_perm _ _).mem_iff.mp (Array.mem_def.mp member)))
    obtain ⟨validator, found, far⟩ := live.validators heze r old
    exact kept _ validator (fun same => other (UInt64.toNat_inj.mp same)) found far
  · rw [builderRegistrations] at member
    rw [builders]
    exact live.builders' heze gloas r member
  · unfold PqRegistrationsDistinct
    rw [validatorRegistrations, builderRegistrations]
    obtain ⟨keys, owners, data, pubkeys⟩ := live.distinct heze
    exact ⟨nodup_map_swapRemoveFirst keys, nodup_map_swapRemoveFirst owners, data, pubkeys⟩

/-- A write of a builder that keeps its key, and keeps it alive if it was, keeps the property. -/
private theorem of_putBuilder (live : PqRegistrationsLive state) (gloas : .glamsterdam ≤ fork)
    {index : Nat} (inside : index < (state.builders gloas).data.size) {builder : Builder}
    (pubkey : builder.pubkey = (state.builders gloas).data[index].pubkey)
    (far : (state.builders gloas).data[index].withdrawableEpoch = FAR_FUTURE_EPOCH →
      builder.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    PqRegistrationsLive (state.putBuilder gloas index inside builder) := by
  refine mk' (fun heze r member => live.validators heze r member)
    (fun heze _ r member => ?_) (fun heze => live.distinct heze)
  obtain ⟨position, first⟩ := live.builders' heze gloas r member
  exact ⟨position, first.set_of_keeps inside pubkey far⟩

end PqRegistrationsLive

/-! ## The steps that write the exits, the builders or the registrations -/

/-- A write of a validator that keeps its exit epoch keeps the property. -/
theorem pqRegistrationsLive_setValidatorAt {position : Nat} {validator old : Validator}
    (live : PqRegistrationsLive state)
    (found : state.validators.data[position]? = some old)
    (sameExit : validator.exitEpoch = old.exitEpoch)
    (set : state.setValidatorAt position validator = .ok after) :
    PqRegistrationsLive after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine live.of_kept rfl rfl rfl fun other current at_ far => ?_
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  by_cases same : other = position
  · subst same
    rw [found, Option.some.injEq] at at_
    subst at_
    exact ⟨validator, Array.getElem?_set_self inside, sameExit.trans far⟩
  · exact ⟨current, by rw [Array.getElem?_set_ne inside (Ne.symm same)]; exact at_, far⟩

/-- Starting the exit of a validator keeps the property. -/
theorem pqRegistrationsLive_initiateValidatorExit {index : ValidatorIndex}
    (live : PqRegistrationsLive state)
    (computed : initiateValidatorExit config state index = .ok after) :
    PqRegistrationsLive after := by
  obtain ⟨_, -, ⟨-, rfl⟩ | ⟨-, _, _, _, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact live
  -- The queue writes only its churn, and the write of the validator only its own position.
  obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine live.of_removed (index := index) rfl rfl rfl fun position current other at_ far => ?_
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  exact ⟨current, by rw [Array.getElem?_set_ne inside (Ne.symm other)]; exact at_, far⟩

/-- Slashing a validator keeps the property. -/
theorem pqRegistrationsLive_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex} (live : PqRegistrationsLive state)
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    PqRegistrationsLive after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  have exited := pqRegistrationsLive_initiateValidatorExit live run.exitedOk
  -- Marking the validator slashed keeps its exit epoch.
  have marked := pqRegistrationsLive_setValidatorAt exited
    (validator := { run.validator with
      slashed := true
      withdrawableEpoch := max run.validator.withdrawableEpoch run.withdrawable })
    (getValidator_eq_ok_iff.mp run.validatorOk) rfl
    (by rw [← setValidator_eq_setValidatorAt]; exact run.markedOk)
  have slashings : PqRegistrationsLive { run.marked with slashings := run.slashings } :=
    marked.of_validators_eq rfl rfl rfl rfl
  obtain ⟨_, lowered⟩ := decreaseBalance_ok run.loweredOk
  obtain ⟨_, raised⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, last⟩ := increaseBalance_ok run.lastOk
  have paid := ((slashings.of_setBalance lowered).of_setBalance raised).of_setBalance last
  -- The cancelled payments are not read by the property.
  rw [run.result_writes]
  exact paid.of_validators_eq rfl rfl rfl rfl

/-- Queueing a consolidation keeps the property. -/
theorem pqRegistrationsLive_queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    (live : PqRegistrationsLive state)
    (computed : queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) :
    PqRegistrationsLive after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  obtain ⟨inside, written⟩ := setValidator_ok run.writtenOk
  -- The churn and the queue keep the registry; the write of the source touches only its position.
  refine live.of_removed (index := sourceIndex)
    (queueConsolidation_validatorPqRegistrations computed)
    (by rw [ConsolidationRun.result, written]; rfl) (by rw [ConsolidationRun.result, written]; rfl)
    fun position current other at_ far => ⟨current, ?_, far⟩
  simp only [written, BeaconState.putValidator,
    Serialization.Ssz.RootedForkList.data_set]
  rw [Array.getElem?_set_ne inside (Ne.symm other)]
  exact at_

/-- A validator PQ registration request keeps the property.

A new registration names a validator of the registry that has not started to exit. -/
private theorem pqRegistrationsLive_processValidatorPqRegistrationRequest
    {heze : .hegota ≤ fork ∧ fork < .pq} {request : ValidatorPQRegistrationRequest}
    (live : PqRegistrationsLive state)
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    PqRegistrationsLive after := by
  obtain ⟨fresh, -⟩ := processValidatorPqRegistrationRequest_provenance computed
  obtain ⟨keys, owners, data, pubkeys⟩ := live.distinct heze
  -- The request writes only the registrations of validators.
  obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq computed
  refine PqRegistrationsLive.mk' (fun _ r member => ?_)
    (fun other gloas r member => live.builders' other gloas r member) (fun _ => ?_)
  · rcases fresh r member with old | ⟨-, -, validator, found, far, -⟩
    · exact live.validators heze r old
    · exact ⟨validator, found, far⟩
  · exact ⟨processValidatorPqRegistrationRequest_keys_nodup computed keys owners,
      processValidatorPqRegistrationRequest_indices_nodup computed owners, data, pubkeys⟩

/-- A builder PQ registration request keeps the property.

It writes only when the first builder with its key has not started to exit. -/
private theorem pqRegistrationsLive_processBuilderPqRegistrationRequest
    {heze : .hegota ≤ fork ∧ fork < .pq} {request : BuilderPQRegistrationRequest}
    (live : PqRegistrationsLive state)
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    PqRegistrationsLive after := by
  obtain ⟨unknown, known⟩ := processBuilderPqRegistrationRequest_eq_ok_iff.mp computed
  cases found : findBuilderByPubkey state (Nat.le_trans (by decide) heze.1)
    request.builderPubkey with
  | none =>
    rw [unknown found]
    exact live
  | some position =>
    obtain ⟨-, written, kept⟩ := known position found
    by_cases counts :
      (state.builders (Nat.le_trans (by decide) heze.1)).data[position].withdrawableEpoch =
          FAR_FUTURE_EPOCH ∧
        (state.builders (Nat.le_trans (by decide) heze.1)).data[position].executionAddress =
          request.sourceAddress ∧
        ∀ other ∈ (state.builderPqRegistrations heze).data, other.pqData ≠ request.pqData
    · obtain ⟨keys, owners, data, pubkeys⟩ := live.distinct heze
      have far := counts.1
      obtain rfl := written counts
      refine PqRegistrationsLive.mk' (fun other r member => live.validators other r member)
        (fun other gloas r member => ?_) (fun _ => ⟨keys, owners,
          processBuilderPqRegistrationRequest_data_nodup computed data,
          processBuilderPqRegistrationRequest_pubkeys_nodup computed pubkeys⟩)
      -- A registration is an old one, or the new one of the key of the request.
      have : r ∈ (state.builderPqRegistrations heze).data ∨
          r = ⟨request.builderPubkey, request.pqData, state.slot⟩ := by
        dsimp only at member
        split at member
        · exact Array.mem_or_eq_of_mem_set member
        · exact Array.mem_push.mp member
      rcases this with old | rfl
      · exact live.builders' other gloas r old
      · exact firstLive_iff.mp ⟨position, found, far⟩
    · rw [kept counts]
      exact live

/-- The PQ registration requests of a payload keep the property. -/
theorem pqRegistrationsLive_processParentPqRegistrations
    {requests : ExecutionRequests preset fork} (live : PqRegistrationsLive state)
    (computed : processParentPqRegistrations state requests = .ok after) :
    PqRegistrationsLive after := by
  by_cases heze : .hegota ≤ fork ∧ fork < .pq
  · unfold processParentPqRegistrations at computed
    rw [dite_eq_left heze] at computed
    obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
    rw [← Array.foldlM_toList] at validators builders
    -- The validator requests run first, then the builder requests, each keeping the property.
    have first : PqRegistrationsLive middle := foldlM_ok_invariant PqRegistrationsLive
      (fun _ _ _ held step => pqRegistrationsLive_processValidatorPqRegistrationRequest held step)
      live validators
    exact foldlM_ok_invariant PqRegistrationsLive
      (fun _ _ _ held step => pqRegistrationsLive_processBuilderPqRegistrationRequest held step)
      first builders
  · exact PqRegistrationsLive.of_not_heze heze

/-- Starting the exit of a builder keeps the property. -/
theorem pqRegistrationsLive_initiateBuilderExit {gloas : .glamsterdam ≤ fork}
    {index : BuilderIndex} (live : PqRegistrationsLive state)
    (computed : initiateBuilderExit config state gloas index = .ok after) :
    PqRegistrationsLive after := by
  have distinct := fun heze => initiateBuilderExit_pqRegistrationsDistinct computed heze
    (live.distinct heze)
  obtain ⟨inside, -, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp computed
  refine PqRegistrationsLive.mk' (fun heze r member => live.validators heze r member)
    (fun heze _ r member => ?_) distinct
  -- No registration of the key of the builder is left, since the keys are distinct.
  have other : r.builderPubkey ≠ (state.builders gloas).data[index.toNat].pubkey :=
    ne_of_mem_swapRemoveFirst (key := fun r : BuilderPQRegistration => r.builderPubkey)
      (live.distinct heze).2.2.2 member
  have old : r ∈ (state.builderPqRegistrations heze).data :=
    Array.mem_def.mpr (List.mem_of_mem_eraseP
      ((swapRemoveFirst_perm _ _).mem_iff.mp (Array.mem_def.mp member)))
  obtain ⟨position, first⟩ := live.builders' heze gloas r old
  -- So the first builder with the key of the registration is not the one that exits.
  refine ⟨position, first.set inside (fun _ same => other same.symm) fun same => ?_⟩
  subst same
  exact absurd first.2.1.symm other

/-- A builder exit request keeps the property. -/
theorem pqRegistrationsLive_processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest} (live : PqRegistrationsLive state)
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    PqRegistrationsLive after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, -, -, -, -, exited⟩
  · exact live
  · exact pqRegistrationsLive_initiateBuilderExit live exited

/-- Below the far future, a builder that may give up its index has started to exit. -/
private theorem withdrawableEpoch_ne_of_isReusableBuilder {epoch : Epoch} {builder : Builder}
    (epochFar : epoch ≠ FAR_FUTURE_EPOCH) (reusable : isReusableBuilder epoch builder = true) :
    builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH := by
  intro far
  simp only [isReusableBuilder, Bool.and_eq_true, decide_eq_true_eq, far] at reusable
  -- The far future is the largest epoch, so the epoch would be the far future.
  have largest : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by
    unfold FAR_FUTURE_EPOCH
    rw [UInt64.toNat_ofNat']
  have le := UInt64.le_iff_toNat_le.mp reusable.1
  have fits := epoch.toNat_lt
  exact epochFar (UInt64.toNat_inj.mp (by omega))

/-- Before PQ, a builder deposit whose preregistration is met keeps the property.

The current epoch must not be the far future. -/
private theorem pqRegistrationsLive_applyBuilderDeposit {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest} (early : fork < .pq) (live : PqRegistrationsLive state)
    (epoch : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH)
    (computed : applyBuilderDeposit config checks state gloas request = .ok after) :
    PqRegistrationsLive after := by
  unfold applyBuilderDeposit at computed
  split at computed
  · rename_i unknown
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
      -- Before PQ no builder of a legacy deposit starts to exit.
      split at computed
      · rename_i legacy
        exact absurd legacy.1 (Nat.not_le_of_lt early)
      cases computed
      have registry := addBuilderToRegistry_registry addedOk
      obtain ⟨builders, rfl⟩ := addBuilderToRegistry_builders addedOk
      refine PqRegistrationsLive.mk' (fun heze r member => live.validators heze r member)
        (fun heze _ r member => ?_) (fun heze => live.distinct heze)
      obtain ⟨position, first⟩ := live.builders' heze gloas r member
      -- No builder holds the key of the new builder, so it is not the key of the registration.
      have other : depositRegistryKey fork request.pubkey ≠ r.builderPubkey := fun same =>
        Array.findFinIdx?_eq_none_iff.mp unknown _ (Array.getElem_mem first.1)
          (beq_iff_eq.mpr (first.2.1.trans same.symm))
      refine ⟨position, ?_⟩
      show FirstLiveAt (builders gloas).data r.builderPubkey position
      rw [registry]
      split
      · -- The new builder takes the index of a builder that has started to exit.
        rename_i inside
        have exiting := withdrawableEpoch_ne_of_isReusableBuilder epoch
          (isReusableBuilder_of_getIndexForNewBuilder_lt inside)
        refine first.set inside (fun _ => other) fun same => ?_
        subst same
        exact absurd first.2.2.1 exiting
      · exact first.push _
    · cases computed
      exact live
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    dsimp only at computed
    -- A top-up keeps the key, and a builder that has not started to exit keeps its epoch.
    split at computed
    · rename_i reset
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact live.of_putBuilder gloas _ rfl fun far => absurd far reset.1
    · obtain ⟨_, same, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      cases computed
      cases same
      exact live.of_putBuilder gloas _ rfl id

/-- A builder deposit request keeps the property, when the current epoch is not the far future.

A new builder may only take the index of a builder that has started to exit. -/
theorem pqRegistrationsLive_processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest} (live : PqRegistrationsLive state)
    (epoch : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH)
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    PqRegistrationsLive after := by
  by_cases heze : .hegota ≤ fork ∧ fork < .pq
  · rcases processBuilderDepositRequest_cases computed with rfl | ⟨records, applied⟩
    · exact live
    -- The use of a preregistration writes only the preregistrations.
    exact pqRegistrationsLive_applyBuilderDeposit (state := { state with
      builderPreregistrations := records }) heze.2 (live.of_validators_eq rfl rfl rfl rfl) epoch
      applied
  · exact PqRegistrationsLive.of_not_heze heze

/-- A withdrawal keeps the property: it lowers the balance of a validator or of a builder. -/
theorem pqRegistrationsLive_applyWithdrawal {withdrawal : Withdrawal}
    (live : PqRegistrationsLive state)
    (computed : applyWithdrawal state withdrawal = .ok after) :
    PqRegistrationsLive after := by
  obtain ⟨run, ⟨named, inside, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · -- The builder keeps its key and its withdrawable epoch, with a lower balance.
    have found := getBuilder_eq_ok_iff.mp (run.builderOk named)
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
    exact live.of_putBuilder named.1 inside (by rw [← found]) fun far => by
      rw [← found]
      exact far
  · obtain ⟨_, set⟩ := decreaseBalance_ok lowered
    exact live.of_setBalance set

/-- The upgrade to Heze starts with no PQ registrations, so the property holds after it. -/
theorem pqRegistrationsLive_upgradeToHeze {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (computed : upgradeToHeze config pre = .ok post) :
    PqRegistrationsLive post := by
  simp only [upgradeToHeze, pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  refine ⟨fun _ r member => ?_, fun _ r member => ?_, fun _ => ?_⟩
  · simp [upgradeHezeFields] at member
  · simp [upgradeHezeFields] at member
  · simp [PqRegistrationsDistinct, upgradeHezeFields]

end EthLib.Consensus
