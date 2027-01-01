module

public import EthLib.Consensus.Transition.ParentPayload
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the PQ registration requests

A request writes only the registrations of its kind, so a payload writes only those two lists.

A request keeps the state, or writes one registration: it replaces its owner's, or joins the end.

A validator whose PQ public key no other validator holds registers, even over its own data.

A builder that sends its registered data again changes nothing, since that data is already held.

Each request keeps one registration per validator or builder, and the unique keys.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- A validator PQ registration request writes only the registrations of validators. -/
theorem processValidatorPqRegistrationRequest_eq {heze : .heze ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    -- The request takes `state` to `after`.
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    -- Only the registrations of validators change.
    ∃ registrations, after = { state with validatorPqRegistrations := registrations } := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  -- Each branch returns the state, or the state with new registrations, or fails.
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

/-- A builder PQ registration request writes only the registrations of builders. -/
theorem processBuilderPqRegistrationRequest_eq {heze : .heze ≤ fork}
    {request : BuilderPQRegistrationRequest}
    -- The request takes `state` to `after`.
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    -- Only the registrations of builders change.
    ∃ registrations, after = { state with builderPqRegistrations := registrations } := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  -- Each branch returns the state, or the state with new registrations, or fails.
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

/-- The PQ registration requests of a payload write only the two lists of registrations. -/
theorem processParentPqRegistrations_eq {requests : ExecutionRequests preset fork}
    -- The PQ registration requests of the payload take `state` to `after`.
    (computed : processParentPqRegistrations state requests = .ok after) :
    -- Only the two lists of registrations change.
    ∃ validatorRegistrations builderRegistrations, after = { state with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations } := by
  -- The writes of the two lists form a relation that each request keeps.
  let Writes : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    ∃ v b, t = { s with validatorPqRegistrations := v, builderPqRegistrations := b }
  have refl : ∀ s, Writes s s := fun s =>
    ⟨s.validatorPqRegistrations, s.builderPqRegistrations, rfl⟩
  have trans : ∀ {s t u}, Writes s t → Writes t u → Writes s u := by
    rintro _ _ _ ⟨_, _, rfl⟩ ⟨v, b, rfl⟩
    exact ⟨v, b, rfl⟩
  unfold processParentPqRegistrations at computed
  split at computed
  · obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
    rw [← Array.foldlM_toList] at validators builders
    have first : Writes state middle := foldlM_ok_rel Writes refl trans (fun s _ t step => by
      obtain ⟨v, rfl⟩ := processValidatorPqRegistrationRequest_eq step
      exact ⟨v, s.builderPqRegistrations, rfl⟩) validators
    have second : Writes middle after := foldlM_ok_rel Writes refl trans (fun s _ t step => by
      obtain ⟨b, rfl⟩ := processBuilderPqRegistrationRequest_eq step
      exact ⟨s.validatorPqRegistrations, b, rfl⟩) builders
    exact trans first second
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact refl _

/-- A payload with no PQ registration request keeps the state. -/
theorem processParentPqRegistrations_of_pqCount_eq_zero {requests : ExecutionRequests preset fork}
    -- The payload carries no PQ registration request.
    (noRequests : requests.pqCount = 0) :
    -- The state does not change.
    processParentPqRegistrations state requests = .ok state := by
  unfold processParentPqRegistrations
  split
  · rename_i heze
    simp only [ExecutionRequests.pqCount, heze, ↓reduceDIte, Nat.add_eq_zero_iff,
      Array.size_eq_zero_iff] at noRequests
    simp [noRequests.1, noRequests.2, bind, Except.bind, pure, Except.pure]
  · rfl

/-! ## The registration that a validator request writes -/

/-- Data that names no target registers for its validator, unless another validator has its key.

The registration records the data, the sweep threshold and the slot of the state. -/
theorem validatorPqRegistration?_of_no_target {heze : .heze ≤ fork} {index : ValidatorIndex}
    {request : ValidatorPQRegistrationRequest}
    -- The first 32 bytes of the data are not all zero.
    (noTarget : pqConsolidationTarget request.pqData = none) :
    -- The result takes one of two forms.
    validatorPqRegistration? state heze index request =
      -- A registration of another validator with the same first 40 bytes blocks the request.
      if (state.validatorPqRegistrations heze).data.any fun registration =>
          registration.validatorIndex != index &&
            validatorPqKey registration.pqData == validatorPqKey request.pqData then .ok none
      -- Otherwise the validator registers the data for itself.
      else .ok (some
        { validatorIndex := index, pqData := request.pqData, targetIndex := index
          sweepThreshold := request.sweepThreshold, slot := state.slot }) := by
  simp only [validatorPqRegistration?, noTarget]
  split <;> rfl

/-- A consolidation writes zero data, a zero sweep threshold and the slot of the state.

Its target is another validator, active and not exiting, that has registered for itself.

So when the link is written, its target points to itself, as the specification requires. -/
theorem validatorPqRegistration?_of_target {heze : .heze ≤ fork} {index : ValidatorIndex}
    {request : ValidatorPQRegistrationRequest} {targetPubkey : BLSPubkey}
    {registration : ValidatorPQRegistration}
    -- The data names a target.
    (target : pqConsolidationTarget request.pqData = some targetPubkey)
    -- The request writes `registration`.
    (computed : validatorPqRegistration? state heze index request = .ok (some registration)) :
    -- The target is a validator at a position that fits an index.
    ∃ (position : Fin state.validators.data.size) (targetIndex : ValidatorIndex),
      findValidatorByPubkey state targetPubkey = some position ∧
      Uint64.ofNatChecked position.val = .ok targetIndex ∧
      -- It is another validator.
      targetIndex ≠ index ∧
      -- It is active, and it has not started to exit.
      isActiveValidator state.validators.data[position] (getCurrentEpoch state) = true ∧
      state.validators.data[position].exitEpoch = FAR_FUTURE_EPOCH ∧
      -- It has a registration for itself.
      ((state.validatorPqRegistrations heze).data.any fun registration =>
        registration.validatorIndex = targetIndex &&
          registration.targetIndex = targetIndex) = true ∧
      -- The request had a zero sweep threshold.
      request.sweepThreshold = 0 ∧
      -- The validator registers zero data with that target.
      registration =
        { validatorIndex := index, pqData := Vector.replicate 80 0, targetIndex
          sweepThreshold := 0, slot := state.slot } := by
  simp only [validatorPqRegistration?, target] at computed
  cases found : findValidatorByPubkey state targetPubkey with
  | none => simp [found, pure, Except.pure] at computed
  | some position =>
    cases indexed : Uint64.ofNatChecked position.val with
    | error _ =>
      simp [found, indexed, bind, Except.bind, liftAccessor, liftArith, Except.mapError] at computed
    | ok targetIndex =>
      simp only [found, indexed, bind, Except.bind, liftAccessor, liftArith, Except.mapError,
        pure, Except.pure] at computed
      try simp only [Fin.getElem_fin] at computed
      by_cases self : targetIndex = index
      · simp [self] at computed
      by_cases zero : request.sweepThreshold = 0
      rotate_left
      · simp [self, zero] at computed
      by_cases active :
          isActiveValidator state.validators.data[position.val] (getCurrentEpoch state)
      rotate_left
      · simp [self, zero, active] at computed
      by_cases staying : state.validators.data[position.val].exitEpoch = FAR_FUTURE_EPOCH
      rotate_left
      · simp [self, zero, active, staying] at computed
      by_cases registered : ((state.validatorPqRegistrations heze).data.any fun r =>
          r.validatorIndex = targetIndex && r.targetIndex = targetIndex) = true
      rotate_left
      · simp [self, zero, active, staying, registered] at computed
      simp only [self, zero, active, staying, registered, ↓reduceIte,
        Except.ok.injEq, Option.some.injEq] at computed
      exact ⟨position, targetIndex, rfl, indexed, self, active, staying, registered, zero,
        computed.symm⟩

/-! ## The state after a request -/

/-- A validator PQ registration request keeps the state, or writes one registration.

Its validator has not started to exit, and its execution credentials name the source address.

The registration replaces the one of that validator, or joins the end. -/
theorem processValidatorPqRegistrationRequest_cases {heze : .heze ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    -- The request takes `state` to `after`.
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    -- The request keeps the state.
    after = state ∨
      -- Or the key of the request finds a validator at a position, with an index.
      ∃ (position : Fin state.validators.data.size) (index : ValidatorIndex)
        (registration : ValidatorPQRegistration),
        findValidatorByPubkey state request.validatorPubkey = some position ∧
        Uint64.ofNatChecked position.val = .ok index ∧
        -- The validator has not started to exit.
        state.validators.data[position].exitEpoch = FAR_FUTURE_EPOCH ∧
        -- Its credentials name an execution address, the source address of the request.
        hasExecutionWithdrawalCredential state.validators.data[position] = true ∧
        credentialAddress state.validators.data[position].withdrawalCredentials =
          request.sourceAddress ∧
        -- The request gives that registration.
        validatorPqRegistration? state heze index request = .ok (some registration) ∧
        -- It replaces the registration of the validator, or joins the end.
        after = { state with validatorPqRegistrations := fun _ =>
          ⟨overwriteOrAppend (state.validatorPqRegistrations heze).data
            (·.validatorIndex == index) registration⟩ } := by
  unfold processValidatorPqRegistrationRequest at computed
  cases found : findValidatorByPubkey state request.validatorPubkey with
  | none =>
    simp only [found, pure, Except.pure, Except.ok.injEq] at computed
    exact .inl computed.symm
  | some position =>
    cases indexed : Uint64.ofNatChecked position.val with
    | error _ =>
      simp [found, indexed, bind, Except.bind, liftAccessor, liftArith, Except.mapError] at computed
    | ok index =>
      simp only [found, indexed, bind, Except.bind, liftAccessor, liftArith, Except.mapError,
        pure, Except.pure] at computed
      try simp only [Fin.getElem_fin] at computed
      by_cases staying : state.validators.data[position.val].exitEpoch = FAR_FUTURE_EPOCH
      rotate_left
      · simp only [staying, ↓reduceIte, Except.ok.injEq] at computed
        exact .inl computed.symm
      by_cases credentials : hasExecutionWithdrawalCredential state.validators.data[position.val]
      rotate_left
      · simp only [staying, credentials, ↓reduceIte, Except.ok.injEq,
          Bool.false_eq_true] at computed
        exact .inl computed.symm
      by_cases source :
          credentialAddress state.validators.data[position.val].withdrawalCredentials =
            request.sourceAddress
      rotate_left
      · simp only [staying, credentials, source, ↓reduceIte,
          Except.ok.injEq] at computed
        exact .inl computed.symm
      simp only [staying, credentials, source, ↓reduceIte] at computed
      cases written : validatorPqRegistration? state heze index request with
      | error _ => simp [written] at computed
      | ok result =>
        cases result with
        | none =>
          simp only [written, Except.ok.injEq] at computed
          exact .inl computed.symm
        | some registration =>
          simp only [written, Except.ok.injEq] at computed
          exact .inr ⟨position, index, registration, rfl, indexed, staying, credentials, source,
            written, computed.symm⟩

/-- A builder PQ registration request keeps the state, or writes one registration.

Its builder has not started to exit, and the request comes from its execution address.

No registration held the data, and the registration replaces the one of the key, or joins the end.
-/
theorem processBuilderPqRegistrationRequest_cases {heze : .heze ≤ fork}
    {request : BuilderPQRegistrationRequest}
    -- The request takes `state` to `after`.
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    -- The request keeps the state.
    after = state ∨
      -- Or the key of the request finds a builder at a position.
      ∃ position : Fin (state.builders (Nat.le_trans (by decide) heze)).data.size,
        findBuilderByPubkey state (Nat.le_trans (by decide) heze) request.builderPubkey =
          some position ∧
        -- The builder has not started to exit.
        (state.builders (Nat.le_trans (by decide) heze)).data[position].withdrawableEpoch =
          FAR_FUTURE_EPOCH ∧
        -- The request comes from its execution address.
        (state.builders (Nat.le_trans (by decide) heze)).data[position].executionAddress =
          request.sourceAddress ∧
        -- No registration held the data of the request.
        ((state.builderPqRegistrations heze).data.any (·.pqData == request.pqData)) = false ∧
        -- The registration of the key takes the data and the slot, or one joins the end.
        after = { state with builderPqRegistrations := fun _ =>
          ⟨overwriteOrAppend (state.builderPqRegistrations heze).data
            (·.builderPubkey == request.builderPubkey)
            { builderPubkey := request.builderPubkey, pqData := request.pqData
              slot := state.slot }⟩ } := by
  unfold processBuilderPqRegistrationRequest at computed
  cases found : findBuilderByPubkey state (Nat.le_trans (by decide) heze) request.builderPubkey with
  | none =>
    simp only [found, pure, Except.pure, Except.ok.injEq] at computed
    exact .inl computed.symm
  | some position =>
    cases indexed : Uint64.ofNatChecked position.val with
    | error _ =>
      simp [found, indexed, bind, Except.bind, liftAccessor, liftArith, Except.mapError] at computed
    | ok _ =>
      simp only [found, indexed, bind, Except.bind, liftAccessor, liftArith, Except.mapError,
        pure, Except.pure] at computed
      try simp only [Fin.getElem_fin] at computed
      by_cases staying :
          (state.builders (Nat.le_trans (by decide) heze)).data[position.val].withdrawableEpoch =
          FAR_FUTURE_EPOCH
      rotate_left
      · simp only [staying, ↓reduceIte, Except.ok.injEq] at computed
        exact .inl computed.symm
      by_cases source :
          (state.builders (Nat.le_trans (by decide) heze)).data[position.val].executionAddress =
          request.sourceAddress
      rotate_left
      · simp only [staying, source, ↓reduceIte,
          Except.ok.injEq] at computed
        exact .inl computed.symm
      simp only [staying, source, ↓reduceIte] at computed
      cases held : (state.builderPqRegistrations heze).data.any (·.pqData == request.pqData)
      · simp only [held, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at computed
        exact .inr ⟨position, rfl, staying, source, rfl, computed.symm⟩
      · simp only [held, ↓reduceIte, Except.ok.injEq] at computed
        exact .inl computed.symm

/-! ## Sending registered data again -/

/-- A builder that sends data some registration already holds changes nothing.

That holds even when the registration is the builder's own, so its slot does not move. -/
theorem processBuilderPqRegistrationRequest_of_held {heze : .heze ≤ fork}
    {request : BuilderPQRegistrationRequest}
    -- Some registration already holds the data of the request.
    (held : ∃ registration ∈ (state.builderPqRegistrations heze).data,
      registration.pqData = request.pqData)
    -- The request takes `state` to `after`.
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    -- The state does not change.
    after = state := by
  rcases processBuilderPqRegistrationRequest_cases computed with same | ⟨-, -, -, -, free, -⟩
  · exact same
  · obtain ⟨registration, member, same⟩ := held
    have heldAny : (state.builderPqRegistrations heze).data.any (·.pqData == request.pqData) :=
      Array.any_eq_true'.mpr ⟨registration, member, by simp [same]⟩
    simp [heldAny] at free

/-- A validator that passes the checks, and whose PQ public key no other validator holds, registers.

Its registration replaces its own, or joins the end, with the slot of the state.

So data it has registered before does not block it. -/
theorem processValidatorPqRegistrationRequest_of_free_key {heze : .heze ≤ fork}
    {request : ValidatorPQRegistrationRequest} {position : Fin state.validators.data.size}
    {index : ValidatorIndex}
    -- The key of the request finds a validator at that position.
    (found : findValidatorByPubkey state request.validatorPubkey = some position)
    -- The position fits the index of the validator.
    (indexed : Uint64.ofNatChecked position.val = .ok index)
    -- The validator has not started to exit.
    (staying : state.validators.data[position].exitEpoch = FAR_FUTURE_EPOCH)
    -- Its credentials name an execution address.
    (credentials : hasExecutionWithdrawalCredential state.validators.data[position] = true)
    -- That address is the source address of the request.
    (source : credentialAddress state.validators.data[position].withdrawalCredentials =
      request.sourceAddress)
    -- The first 32 bytes of the data are not all zero.
    (noTarget : pqConsolidationTarget request.pqData = none)
    -- Every registration with the same PQ public key is the validator's own.
    (own : ∀ registration ∈ (state.validatorPqRegistrations heze).data,
      validatorPqKey registration.pqData = validatorPqKey request.pqData →
        registration.validatorIndex = index) :
    -- The registration of the validator takes the data, the sweep threshold and the slot.
    processValidatorPqRegistrationRequest state heze request = .ok { state with
      validatorPqRegistrations := fun _ =>
        ⟨overwriteOrAppend (state.validatorPqRegistrations heze).data (·.validatorIndex == index)
          { validatorIndex := index, pqData := request.pqData, targetIndex := index
            sweepThreshold := request.sweepThreshold, slot := state.slot }⟩ } := by
  have free : ((state.validatorPqRegistrations heze).data.any fun registration =>
      registration.validatorIndex != index &&
        validatorPqKey registration.pqData == validatorPqKey request.pqData) = false := by
    refine Bool.eq_false_iff.mpr fun clashing => ?_
    obtain ⟨registration, member, clash⟩ := Array.any_eq_true'.mp clashing
    simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at clash
    exact clash.1 (own registration member clash.2)
  unfold processValidatorPqRegistrationRequest
  simp only [found, indexed, bind, Except.bind, liftAccessor, liftArith, Except.mapError, pure,
    Except.pure, staying, credentials, source, ↓reduceIte,
    validatorPqRegistration?_of_no_target noTarget, free, Bool.false_eq_true]

/-! ## Unique registrations -/

/-- Writing an entry gives the new entry and the others but the first that the test accepts. -/
theorem overwriteOrAppend_perm {α : Type} {entries : Array α} {isOwn : α → Bool} {entry : α} :
    -- The entries after the write are those, in some order.
    (overwriteOrAppend entries isOwn entry).toList.Perm
      (entry :: entries.toList.eraseP isOwn) := by
  unfold overwriteOrAppend
  cases found : entries.findFinIdx? isOwn with
  | none =>
    -- No entry is accepted, so nothing is erased and the new one joins the end.
    have free : ∀ a ∈ entries.toList, ¬isOwn a := fun a member => by
      simpa using Array.findFinIdx?_eq_none_iff.mp found a (Array.mem_toList_iff.mp member)
    rw [List.eraseP_of_forall_not free, Array.toList_push]
    exact List.perm_append_singleton _ _
  | some position =>
    obtain ⟨own, before⟩ := Array.findFinIdx?_eq_some_iff.mp found
    have bound : position.val < entries.toList.length := by simp
    -- No entry before the position is accepted.
    have free : ∀ a ∈ entries.toList.take position.val, ¬isOwn a := fun a member => by
      obtain ⟨i, small, rfl⟩ := List.mem_take_iff_getElem.mp member
      have lt : i < position.val := Nat.lt_of_lt_of_le small (Nat.min_le_left _ _)
      simpa using before ⟨i, Nat.lt_trans lt position.isLt⟩ lt
    -- The list splits at the accepted entry, which the write replaces.
    have erased : entries.toList.eraseP isOwn =
        entries.toList.take position.val ++ entries.toList.drop (position.val + 1) := by
      conv => lhs; rw [← List.take_append_drop position.val entries.toList,
        List.drop_eq_getElem_cons bound]
      rw [List.eraseP_append_right _ free, List.eraseP_cons_of_pos (by simpa using own)]
    rw [Array.toList_set, List.set_eq_take_append_cons_drop, ite_eq_left bound, erased]
    exact List.perm_middle

/-- With unique values, erasing the first entry of a value leaves none with that value. -/
private theorem ne_of_mem_eraseP_of_nodup_map {α β : Type} [BEq β] [LawfulBEq β] {f : α → β}
    {value : β} {entries : List α}
    -- No two entries have the same value.
    (unique : (entries.map f).Nodup) :
    -- No entry that stays has that value.
    ∀ other ∈ entries.eraseP (f · == value), f other ≠ value := by
  induction entries with
  | nil => simp
  | cons head tail ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    intro other member same
    by_cases own : f head = value
    · rw [List.eraseP_cons_of_pos (by simpa using own)] at member
      exact unique.1 (List.mem_map.mpr ⟨other, member, same.trans own.symm⟩)
    · rw [List.eraseP_cons_of_neg (by simpa using own), List.mem_cons] at member
      rcases member with rfl | member
      · exact own same
      · exact ih unique.2 other member same

/-- A new entry joins a sublist of unique values when its value is none of theirs. -/
private theorem nodup_map_cons_of_sublist {α β : Type} {f : α → β} {entry : α}
    {kept entries : List α}
    -- No two entries have the same value.
    (unique : (entries.map f).Nodup)
    -- The kept entries are some of them.
    (sublist : kept.Sublist entries)
    -- No kept entry has the value of the new one.
    (fresh : ∀ other ∈ kept, f other ≠ f entry) :
    -- The values stay unique.
    ((entry :: kept).map f).Nodup := by
  refine List.nodup_cons.mpr ⟨fun member => ?_, unique.sublist (sublist.map f)⟩
  obtain ⟨other, inKept, same⟩ := List.mem_map.mp member
  exact fresh other inKept same

/-- From Heze: the registrations hold one entry per validator and per builder, with unique keys.

Registrations for itself have unique PQ public keys, and those of builders unique PQ data. -/
structure PqRegistrationsUnique (state : BeaconState preset fork) (heze : .heze ≤ fork) :
    Prop where
  /-- No two registrations of validators are of the same validator. -/
  validatorIndices :
    ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup
  /-- No two registrations of validators for themselves have the same PQ public key. -/
  validatorKeys :
    (((state.validatorPqRegistrations heze).data.toList.filter fun registration =>
      registration.targetIndex == registration.validatorIndex).map
        fun registration => validatorPqKey registration.pqData).Nodup
  /-- No two registrations of builders are of the same BLS key. -/
  builderPubkeys :
    ((state.builderPqRegistrations heze).data.toList.map (·.builderPubkey)).Nodup
  /-- No two registrations of builders hold the same PQ data. -/
  builderPqData : ((state.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup

/-- The Heze upgrade starts with unique registrations, since it starts with none. -/
theorem pqRegistrationsUnique_upgradeToHeze {config : Config}
    {pre : BeaconState preset .glamsterdam} {post : BeaconState preset .heze}
    {heze : Fork.heze ≤ Fork.heze}
    -- The upgrade takes `pre` to `post`.
    (computed : upgradeToHeze config pre = .ok post) :
    -- The registrations of `post` are unique.
    PqRegistrationsUnique post heze := by
  cases computed
  constructor <;> exact List.nodup_nil

/-- A validator PQ registration request keeps the registrations unique. -/
theorem pqRegistrationsUnique_processValidatorPqRegistrationRequest {heze : .heze ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    -- The registrations of `state` are unique.
    (unique : PqRegistrationsUnique state heze)
    -- The request takes `state` to `after`.
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    -- The registrations of `after` are unique.
    PqRegistrationsUnique after heze := by
  rcases processValidatorPqRegistrationRequest_cases computed with
    rfl | ⟨_, index, registration, -, -, -, -, -, written, rfl⟩
  · exact unique
  -- The registration is of the validator, and one for itself has a key that no other one holds.
  have shape : registration.validatorIndex = index ∧
      (registration.targetIndex = registration.validatorIndex →
        ∀ other ∈ (state.validatorPqRegistrations heze).data.toList,
          other.validatorIndex ≠ index →
            validatorPqKey other.pqData ≠ validatorPqKey registration.pqData) := by
    cases target : pqConsolidationTarget request.pqData with
    | none =>
      rw [validatorPqRegistration?_of_no_target target] at written
      split at written
      · cases written
      rename_i free
      cases written
      refine ⟨rfl, fun _ other member different same => free ?_⟩
      exact Array.any_eq_true'.mpr
        ⟨other, Array.mem_toList_iff.mp member, by simp [different, same]⟩
    | some _ =>
      obtain ⟨_, _, -, -, different, -, -, -, -, rfl⟩ :=
        validatorPqRegistration?_of_target target written
      exact ⟨rfl, fun self => absurd self different⟩
  obtain ⟨owner, freshKey⟩ := shape
  have perm := overwriteOrAppend_perm (entries := (state.validatorPqRegistrations heze).data)
    (isOwn := (·.validatorIndex == index)) (entry := registration)
  -- No registration that stays is of the validator.
  have others := ne_of_mem_eraseP_of_nodup_map (value := index) unique.validatorIndices
  refine ⟨?_, ?_, unique.builderPubkeys, unique.builderPqData⟩
  · exact (perm.map _).nodup_iff.mpr (nodup_map_cons_of_sublist unique.validatorIndices
      List.eraseP_sublist (owner ▸ others))
  · refine ((perm.filter _).map _).nodup_iff.mpr ?_
    by_cases self : registration.targetIndex = registration.validatorIndex
    · rw [List.filter_cons_of_pos (by simpa using self)]
      refine nodup_map_cons_of_sublist unique.validatorKeys (List.eraseP_sublist.filter _)
        fun other member => ?_
      have stays := (List.mem_filter.mp member).1
      exact freshKey self other (List.mem_of_mem_eraseP stays) (others other stays)
    -- A consolidation is not among the registrations for itself.
    · rw [List.filter_cons_of_neg (by simpa using self)]
      exact unique.validatorKeys.sublist ((List.eraseP_sublist.filter _).map _)

/-- A builder PQ registration request keeps the registrations unique. -/
theorem pqRegistrationsUnique_processBuilderPqRegistrationRequest {heze : .heze ≤ fork}
    {request : BuilderPQRegistrationRequest}
    -- The registrations of `state` are unique.
    (unique : PqRegistrationsUnique state heze)
    -- The request takes `state` to `after`.
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    -- The registrations of `after` are unique.
    PqRegistrationsUnique after heze := by
  rcases processBuilderPqRegistrationRequest_cases computed with
    rfl | ⟨_, -, -, -, free, rfl⟩
  · exact unique
  have perm := overwriteOrAppend_perm (entries := (state.builderPqRegistrations heze).data)
    (isOwn := (·.builderPubkey == request.builderPubkey))
    (entry := { builderPubkey := request.builderPubkey, pqData := request.pqData
                slot := state.slot })
  refine ⟨unique.validatorIndices, unique.validatorKeys, ?_, ?_⟩
  · exact (perm.map _).nodup_iff.mpr (nodup_map_cons_of_sublist unique.builderPubkeys
      List.eraseP_sublist (ne_of_mem_eraseP_of_nodup_map unique.builderPubkeys))
  · refine (perm.map _).nodup_iff.mpr (nodup_map_cons_of_sublist unique.builderPqData
      List.eraseP_sublist fun other member same => ?_)
    -- No registration held the new data.
    have held : (state.builderPqRegistrations heze).data.any (·.pqData == request.pqData) :=
      Array.any_eq_true'.mpr
        ⟨other, Array.mem_toList_iff.mp (List.mem_of_mem_eraseP member), by simpa using same⟩
    simp [held] at free

/-- The PQ registration requests of a payload keep the registrations unique. -/
theorem pqRegistrationsUnique_processParentPqRegistrations {heze : .heze ≤ fork}
    {requests : ExecutionRequests preset fork}
    -- The registrations of `state` are unique.
    (unique : PqRegistrationsUnique state heze)
    -- The PQ registration requests of the payload take `state` to `after`.
    (computed : processParentPqRegistrations state requests = .ok after) :
    -- The registrations of `after` are unique.
    PqRegistrationsUnique after heze := by
  -- Each request keeps the registrations unique, so both folds do.
  let Keeps : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    PqRegistrationsUnique s heze → PqRegistrationsUnique t heze
  have refl : ∀ s, Keeps s s := fun _ held => held
  have trans : ∀ {s t u}, Keeps s t → Keeps t u → Keeps s u := fun first second held =>
    second (first held)
  unfold processParentPqRegistrations at computed
  rw [dite_eq_left heze] at computed
  obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : Keeps state middle := foldlM_ok_rel Keeps refl trans (fun _ _ _ step held =>
    pqRegistrationsUnique_processValidatorPqRegistrationRequest held step) validators
  have second : Keeps middle after := foldlM_ok_rel Keeps refl trans (fun _ _ _ step held =>
    pqRegistrationsUnique_processBuilderPqRegistrationRequest held step) builders
  exact second (first unique)

end EthLib.Consensus
