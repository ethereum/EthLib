module

public import EthLib.Consensus.Transition.ParentPayload
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Mutators

/-!
# Proofs: the PQ registration requests

A PQ registration request that succeeds writes only the registrations of its kind.

So the PQ registration requests of a payload write only the two lists of registrations.

They keep the validator keys, the builder data and the owners of the registrations distinct.

Each registration they add or replace is the one that a request names, as [EIP-8483] allows.

A validator gets one only before its exit starts, from the address of its execution credentials.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/03b1c726e1f3c8a2a3ad3a9793e7253c110bb811/EIPS/eip-8483.md#replacing-instead-of-dropping-existing-registrations
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- A validator PQ registration request writes only the registrations of validators. -/
theorem processValidatorPqRegistrationRequest_eq {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    ∃ registrations, after = { state with validatorPqRegistrations := registrations } := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  -- Each branch returns the state, or the state with new registrations, or fails.
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

/-- A builder PQ registration request writes only the registrations of builders. -/
theorem processBuilderPqRegistrationRequest_eq {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    ∃ registrations, after = { state with builderPqRegistrations := registrations } := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  -- Each branch returns the state, or the state with new registrations, or fails.
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

/-- The PQ registration requests of a payload write only the two lists of registrations. -/
theorem processParentPqRegistrations_eq {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after) :
    ∃ validatorRegistrations builderRegistrations, after = { state with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations } := by
  -- The writes of the registrations form a frame that each request keeps.
  let Writes : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    ∃ v b, t = { s with validatorPqRegistrations := v, builderPqRegistrations := b }
  have refl : ∀ s, Writes s s := fun s =>
    ⟨s.validatorPqRegistrations, s.builderPqRegistrations, rfl⟩
  have trans : ∀ {s t u}, Writes s t → Writes t u → Writes s u := by
    rintro _ _ _ ⟨_, _, rfl⟩ ⟨v, b, rfl⟩
    exact ⟨v, b, rfl⟩
  unfold processParentPqRegistrations at computed
  split at computed
  · rename_i heze
    obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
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

/-- A key outside a list of entries is the key of no entry, when no entry has that key. -/
private theorem key_not_mem {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β} {list : Array α}
    {item : α} (fresh : ¬(list.any fun x => keys x == keys item) = true) :
    keys item ∉ list.toList.map keys := by
  intro mem
  obtain ⟨entry, member, same⟩ := List.mem_map.mp mem
  apply fresh
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨entry, member, by simp [same]⟩

/-- Writing an entry with a fresh key keeps the keys distinct. -/
private theorem nodup_map_set {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {index : Nat} {inside : index < list.size} {item : α}
    (distinct : (list.toList.map keys).Nodup)
    (fresh : ¬(list.any fun x => keys x == keys item) = true) :
    ((list.set index item inside).toList.map keys).Nodup := by
  rw [Array.toList_set, List.map_set]
  have freshKey := key_not_mem fresh
  generalize list.toList.map keys = values at distinct freshKey
  clear inside fresh
  induction values generalizing index with
  | nil => simp
  | cons head tail ih =>
    rw [List.nodup_cons] at distinct
    cases index with
    | zero => exact List.nodup_cons.mpr ⟨fun h => freshKey (by simp [h]), distinct.2⟩
    | succ n =>
      refine List.nodup_cons.mpr ⟨fun h => ?_, ih distinct.2 (fun h => freshKey (by simp [h]))⟩
      rcases List.mem_or_eq_of_mem_set h with h | h
      · exact distinct.1 h
      · exact freshKey (by simp [h])

/-- Appending an entry with a fresh key keeps the keys distinct. -/
private theorem nodup_map_push {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {item : α} (distinct : (list.toList.map keys).Nodup)
    (fresh : ¬(list.any fun x => keys x == keys item) = true) :
    ((list.push item).toList.map keys).Nodup := by
  rw [Array.toList_push, List.map_append, List.nodup_append]
  refine ⟨distinct, by simp, fun _ mem _ named => ?_⟩
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at named
  exact fun equal => key_not_mem fresh (named ▸ equal ▸ mem)

/-- No registration of another validator has the key of the given registration. -/
private def KeyFree (list : Array ValidatorPQRegistration) (item : ValidatorPQRegistration) :
    Prop :=
  ¬(list.any fun registration => registration.validatorIndex != item.validatorIndex &&
    pqKey registration.pqData == pqKey item.pqData) = true

/-- If no other validator has the key of a registration, registrations of others have other keys.

Two positions of the list can hold one owner, so the index, not the position, is compared. -/
private theorem pqKey_ne_of_keyFree {list : Array ValidatorPQRegistration}
    {item : ValidatorPQRegistration} (fresh : KeyFree list item) {j : Nat} (inside : j < list.size)
    (other : list[j].validatorIndex ≠ item.validatorIndex) :
    pqKey list[j].pqData ≠ pqKey item.pqData := fun same =>
  fresh (Array.any_iff_exists.mpr ⟨j, inside, Nat.zero_le _, by simp [inside, other, same]⟩)

/-- Writing a registration over that of its owner keeps the keys distinct.

The owners must be distinct, and no other validator may have the new key. -/
private theorem keys_nodup_set_found {list : Array ValidatorPQRegistration}
    {found : Fin list.size} {item : ValidatorPQRegistration}
    (keys : (list.toList.map (pqKey ·.pqData)).Nodup)
    (owners : (list.toList.map (·.validatorIndex)).Nodup)
    (hit : list.findFinIdx? (·.validatorIndex == item.validatorIndex) = some found)
    (fresh : KeyFree list item) :
    ((list.set found item found.isLt).toList.map (pqKey ·.pqData)).Nodup := by
  have own : list[found].validatorIndex = item.validatorIndex := by
    simpa using (Array.findFinIdx?_eq_some_iff.mp hit).1
  by_cases kept : pqKey list[found].pqData = pqKey item.pqData
  -- The request keeps the key at that position, so the list of keys does not change.
  · rw [Array.toList_set, List.map_set]
    have unchanged : (list.toList.map (pqKey ·.pqData)).set found (pqKey item.pqData) =
        list.toList.map (pqKey ·.pqData) := by
      have inside : found.val < (list.toList.map (pqKey ·.pqData)).length := by simp
      have read : (list.toList.map (pqKey ·.pqData))[found.val] = pqKey item.pqData := by
        simpa using kept
      rw [← read]
      exact List.set_getElem_self inside
    rw [unchanged]
    exact keys
  -- Otherwise no registration has the new key.
  -- No other validator has it, and the old data of the validator had another key.
  refine nodup_map_set (keys := fun r : ValidatorPQRegistration => pqKey r.pqData) keys
    fun hit => ?_
  obtain ⟨j, inside, -, same⟩ := Array.any_iff_exists.mp hit
  have same : pqKey list[j].pqData = pqKey item.pqData := by simpa using same.2
  by_cases other : list[j].validatorIndex = item.validatorIndex
  -- Two positions with one owner are one position, since the owners are distinct.
  · have equal : j = found.val := owners.eq_of_getElem_eq (by simpa using inside) (by simp)
      (by simpa using other.trans own.symm)
    subst equal
    exact kept same
  · exact pqKey_ne_of_keyFree fresh inside other same

/-- Appending the registration of a validator that has none keeps the keys distinct.

No other validator may have its key. -/
private theorem keys_nodup_push_missing {list : Array ValidatorPQRegistration}
    {item : ValidatorPQRegistration} (keys : (list.toList.map (pqKey ·.pqData)).Nodup)
    (miss : list.findFinIdx? (·.validatorIndex == item.validatorIndex) = none)
    (fresh : KeyFree list item) :
    ((list.push item).toList.map (pqKey ·.pqData)).Nodup := by
  refine nodup_map_push (keys := fun r : ValidatorPQRegistration => pqKey r.pqData) keys
    fun hit => ?_
  obtain ⟨j, inside, -, same⟩ := Array.any_iff_exists.mp hit
  rw [Array.findFinIdx?_eq_none_iff] at miss
  have other : list[j].validatorIndex ≠ item.validatorIndex := fun equal =>
    miss list[j] (Array.getElem_mem inside) (by simp [equal])
  exact pqKey_ne_of_keyFree fresh inside other (by simpa using same.2)

/-- A validator PQ registration request keeps the first 36 bytes of the registered data distinct.

So if no two registrations share a key or a validator, no two validators come to hold one PQ key.

A validator may send its own key again, so two registrations of one validator could share it. -/
theorem processValidatorPqRegistrationRequest_keys_nodup {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after)
    (distinct : ((state.validatorPqRegistrations heze).data.toList.map (pqKey ·.pqData)).Nodup)
    (owners : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup) :
    ((after.validatorPqRegistrations heze).data.toList.map (pqKey ·.pqData)).Nodup := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try dsimp only
  all_goals first
    | with_reducible exact distinct
    -- The request writes over the registration of its validator.
    | (rename_i fresh _ _ hit
       exact keys_nodup_set_found distinct owners hit fresh)
    -- The request appends a registration for a validator that has none.
    | (rename_i fresh _ miss
       exact keys_nodup_push_missing distinct miss fresh)

/-- A builder PQ registration request keeps the registered data of builders distinct. -/
theorem processBuilderPqRegistrationRequest_data_nodup {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after)
    (distinct : ((state.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup) :
    ((after.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try dsimp only
  all_goals first
    | with_reducible exact distinct
    | (refine nodup_map_set (keys := fun r : BuilderPQRegistration => r.pqData) distinct ?_
       assumption)
    | (refine nodup_map_push (keys := fun r : BuilderPQRegistration => r.pqData) distinct ?_
       assumption)

/-- Writing an entry over the entry of its owner keeps the owners distinct. -/
private theorem nodup_map_set_found {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {found : Fin list.size} {item : α} (distinct : (list.toList.map keys).Nodup)
    (hit : list.findFinIdx? (fun x => keys x == keys item) = some found) :
    ((list.set found item found.isLt).toList.map keys).Nodup := by
  have same : keys list[found] = keys item := by
    simpa using (Array.findFinIdx?_eq_some_iff.mp hit).1
  have kept : (list.toList.map keys).set found (keys item) = list.toList.map keys := by
    apply List.ext_getElem (by simp)
    intro n _ _
    rw [List.getElem_set]
    split
    · rename_i equal
      subst equal
      simpa using same.symm
    · rfl
  rw [Array.toList_set, List.map_set, kept]
  exact distinct

/-- Appending an entry whose owner has no entry keeps the owners distinct. -/
private theorem nodup_map_push_missing {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {item : α} (distinct : (list.toList.map keys).Nodup)
    (miss : list.findFinIdx? (fun x => keys x == keys item) = none) :
    ((list.push item).toList.map keys).Nodup := by
  refine nodup_map_push distinct fun hit => ?_
  rw [Array.findFinIdx?_eq_none_iff] at miss
  obtain ⟨index, inside⟩ := Array.any_iff_exists.mp hit
  exact miss list[index] (Array.getElem_mem inside.2.2.1) inside.2.2.2

/-- A validator PQ registration request keeps at most one registration for each validator. -/
theorem processValidatorPqRegistrationRequest_indices_nodup {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after)
    (distinct : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup) :
    ((after.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try dsimp only
  all_goals first
    | with_reducible exact distinct
    | (refine nodup_map_set_found (keys := fun r : ValidatorPQRegistration => r.validatorIndex)
         distinct ?_
       assumption)
    | (refine nodup_map_push_missing (keys := fun r : ValidatorPQRegistration => r.validatorIndex)
         distinct ?_
       assumption)

/-- A builder PQ registration request keeps at most one registration for each builder key. -/
theorem processBuilderPqRegistrationRequest_pubkeys_nodup {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after)
    (distinct : ((state.builderPqRegistrations heze).data.toList.map (·.builderPubkey)).Nodup) :
    ((after.builderPqRegistrations heze).data.toList.map (·.builderPubkey)).Nodup := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try dsimp only
  all_goals first
    | with_reducible exact distinct
    | (refine nodup_map_set_found (keys := fun r : BuilderPQRegistration => r.builderPubkey)
         distinct ?_
       assumption)
    | (refine nodup_map_push_missing (keys := fun r : BuilderPQRegistration => r.builderPubkey)
         distinct ?_
       assumption)

/-- Removing the registration of a validator keeps the keys and the owners distinct. -/
theorem removeValidatorPqRegistration_nodup {heze : .hegota ≤ fork ∧ fork < .pq}
    {index : ValidatorIndex}
    {β : Type} {keys : ValidatorPQRegistration → β}
    (distinct : ((state.validatorPqRegistrations heze).data.toList.map keys).Nodup) :
    (((removeValidatorPqRegistration state index).validatorPqRegistrations heze).data.toList.map
      keys).Nodup := by
  exact nodup_map_swapRemoveFirst distinct

/-- Removing the registration of a builder key keeps the data and the owners distinct. -/
theorem removeBuilderPqRegistration_nodup {heze : .hegota ≤ fork ∧ fork < .pq}
    {pubkey : Cryptography.Bls.BLSPubkey} {β : Type} {keys : BuilderPQRegistration → β}
    (distinct : ((state.builderPqRegistrations heze).data.toList.map keys).Nodup) :
    (((removeBuilderPqRegistration state pubkey).builderPqRegistrations heze).data.toList.map
      keys).Nodup := by
  exact nodup_map_swapRemoveFirst distinct

/-- The registrations from Heze hold distinct keys and distinct owners.

For validators the key is the first 36 bytes of the data, and for builders it is all 40 bytes.

The PQ fork keeps only the first 36 bytes of a builder's data, so two builders can share a key. -/
def PqRegistrationsDistinct (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .pq) : Prop :=
  ((state.validatorPqRegistrations heze).data.toList.map (pqKey ·.pqData)).Nodup ∧
    ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup ∧
    ((state.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup ∧
    ((state.builderPqRegistrations heze).data.toList.map (·.builderPubkey)).Nodup

/-- The PQ registration requests of a payload keep the keys and the owners distinct. -/
theorem processParentPqRegistrations_distinct {requests : ExecutionRequests preset fork}
    {heze : .hegota ≤ fork ∧ fork < .pq}
    (computed : processParentPqRegistrations state requests = .ok after)
    (distinct : PqRegistrationsDistinct state heze) : PqRegistrationsDistinct after heze := by
  let Keeps : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    PqRegistrationsDistinct s heze → PqRegistrationsDistinct t heze
  have refl : ∀ s, Keeps s s := fun _ => id
  have trans : ∀ {s t u}, Keeps s t → Keeps t u → Keeps s u := fun one two => two ∘ one
  unfold processParentPqRegistrations at computed
  simp only [heze, and_self, ↓reduceDIte] at computed
  obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : Keeps state middle := foldlM_ok_rel Keeps refl trans (fun s _ t step held => by
    obtain ⟨keys, indices, data, pubkeys⟩ := held
    obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq step
    exact ⟨processValidatorPqRegistrationRequest_keys_nodup step keys indices,
      processValidatorPqRegistrationRequest_indices_nodup step indices, data, pubkeys⟩) validators
  have second : Keeps middle after := foldlM_ok_rel Keeps refl trans (fun s _ t step held => by
    obtain ⟨keys, indices, data, pubkeys⟩ := held
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq step
    exact ⟨keys, indices, processBuilderPqRegistrationRequest_data_nodup step data,
      processBuilderPqRegistrationRequest_pubkeys_nodup step pubkeys⟩) builders
  exact second (first distinct)

/-! ## Where the registrations of a payload come from -/

/-- A validator PQ registration request keeps the state, or writes one registration of its owner.

That validator has not started to exit, and its execution credentials name the source address.

The registration replaces the one of its validator, or joins the end. -/
theorem processValidatorPqRegistrationRequest_cases {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : ValidatorPQRegistrationRequest}
    (h : processValidatorPqRegistrationRequest state heze request = .ok after) :
    after = state ∨
      ∃ (pos : Fin state.validators.data.size) (index : ValidatorIndex),
        findValidatorByPubkey state request.validatorPubkey = some pos ∧
          Uint64.ofNatChecked pos.val = .ok index ∧
          state.validators.data[pos].exitEpoch = FAR_FUTURE_EPOCH ∧
          hasExecutionWithdrawalCredential state.validators.data[pos] = true ∧
          credentialAddress state.validators.data[pos].withdrawalCredentials =
            request.sourceAddress ∧
          (after = { state with validatorPqRegistrations := fun _ =>
              ⟨(state.validatorPqRegistrations heze).data.push
                ⟨index, request.pqData, index, request.sweepThreshold, state.slot⟩⟩ } ∨
            ∃ f : Fin (state.validatorPqRegistrations heze).data.size,
              (state.validatorPqRegistrations heze).data.findFinIdx?
                  (·.validatorIndex == index) = some f ∧
                after = { state with validatorPqRegistrations := fun _ =>
                  ⟨(state.validatorPqRegistrations heze).data.set f
                    ⟨index, request.pqData, index, request.sweepThreshold, state.slot⟩⟩ }) := by
  dsimp only [processValidatorPqRegistrationRequest] at h
  cases hfind : findValidatorByPubkey state request.validatorPubkey with
  | none =>
    rw [hfind] at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    exact Or.inl ((Except.ok.injEq _ _).mp h).symm
  | some pos =>
    rw [hfind] at h
    dsimp only at h
    cases hidx : Uint64.ofNatChecked pos.val with
    | error _ =>
      rw [hidx] at h
      dsimp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind] at h
      cases h
    | ok validatorIndex =>
      rw [hidx] at h
      dsimp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure,
        Except.pure] at h
      by_cases hexit :
          (state.validators.data[pos].exitEpoch == FAR_FUTURE_EPOCH) = true
      · rw [hexit] at h
        simp only [↓reduceIte] at h
        by_cases hcomp :
            hasExecutionWithdrawalCredential (state.validators.data[pos]) = true
        · rw [hcomp] at h
          simp only [↓reduceIte] at h
          by_cases haddr :
              (credentialAddress state.validators.data[pos].withdrawalCredentials ==
                request.sourceAddress) = true
          · rw [haddr] at h
            simp only [↓reduceIte] at h
            by_cases hany :
                ((state.validatorPqRegistrations heze).data.any fun registration =>
                  registration.validatorIndex != validatorIndex &&
                    pqKey registration.pqData == pqKey request.pqData) = true
            · rw [hany] at h
              simp only [↓reduceIte] at h
              exact Or.inl ((Except.ok.injEq _ _).mp h).symm
            · have hanyF :
                  ((state.validatorPqRegistrations heze).data.any fun registration =>
                    registration.validatorIndex != validatorIndex &&
                      pqKey registration.pqData == pqKey request.pqData) = false :=
                Bool.eq_false_iff.mpr hany
              rw [hanyF] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases hslot :
                  (state.validatorPqRegistrations heze).data.findFinIdx?
                    (fun x => x.validatorIndex == validatorIndex) with
              | none =>
                rw [hslot] at h
                dsimp only at h
                exact Or.inr ⟨pos, validatorIndex, rfl, hidx, beq_iff_eq.mp hexit, hcomp,
                  beq_iff_eq.mp haddr, Or.inl ((Except.ok.injEq _ _).mp h).symm⟩
              | some found =>
                rw [hslot] at h
                dsimp only at h
                exact Or.inr ⟨pos, validatorIndex, rfl, hidx, beq_iff_eq.mp hexit, hcomp,
                  beq_iff_eq.mp haddr, Or.inr ⟨found, hslot, ((Except.ok.injEq _ _).mp h).symm⟩⟩
          · have haddrF :
                (credentialAddress state.validators.data[pos].withdrawalCredentials ==
                  request.sourceAddress) = false :=
              Bool.eq_false_iff.mpr haddr
            rw [haddrF] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            exact Or.inl ((Except.ok.injEq _ _).mp h).symm
        · have hcompF :
              hasExecutionWithdrawalCredential (state.validators.data[pos]) = false :=
            Bool.eq_false_iff.mpr hcomp
          rw [hcompF] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact Or.inl ((Except.ok.injEq _ _).mp h).symm
      · have hexitF :
            (state.validators.data[pos].exitEpoch == FAR_FUTURE_EPOCH) = false :=
          Bool.eq_false_iff.mpr hexit
        rw [hexitF] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact Or.inl ((Except.ok.injEq _ _).mp h).symm

/-- A builder PQ registration request keeps the state, or writes the registration of its key.

It writes only when no registration has the PQ data of the request. -/
theorem processBuilderPqRegistrationRequest_cases {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    (h : processBuilderPqRegistrationRequest state heze request = .ok after) :
    after = state ∨
      (state.builderPqRegistrations heze).data.any (·.pqData == request.pqData) = false ∧
        (after = { state with builderPqRegistrations := fun _ =>
            ⟨(state.builderPqRegistrations heze).data.push
              ⟨request.builderPubkey, request.pqData, state.slot⟩⟩ } ∨
          ∃ f : Fin (state.builderPqRegistrations heze).data.size,
            (state.builderPqRegistrations heze).data.findFinIdx?
                (·.builderPubkey == request.builderPubkey) = some f ∧
              after = { state with builderPqRegistrations := fun _ =>
                ⟨(state.builderPqRegistrations heze).data.set f
                  ⟨request.builderPubkey, request.pqData, state.slot⟩⟩ }) := by
  dsimp only [processBuilderPqRegistrationRequest] at h
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  cases hfind : findBuilderByPubkey state gloas request.builderPubkey with
  | none =>
    rw [hfind] at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    exact Or.inl ((Except.ok.injEq _ _).mp h).symm
  | some pos =>
    rw [hfind] at h
    dsimp only at h
    cases hidx : Uint64.ofNatChecked pos.val with
    | error _ =>
      rw [hidx] at h
      dsimp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind] at h
      cases h
    | ok _ =>
      rw [hidx] at h
      dsimp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure,
        Except.pure] at h
      by_cases hexit :
          ((state.builders gloas).data[pos].withdrawableEpoch == FAR_FUTURE_EPOCH) = true
      · rw [hexit] at h
        simp only [↓reduceIte] at h
        by_cases haddr :
            ((state.builders gloas).data[pos].executionAddress == request.sourceAddress) = true
        · rw [haddr] at h
          simp only [↓reduceIte] at h
          by_cases hany :
              (state.builderPqRegistrations heze).data.any
                (fun x => x.pqData == request.pqData) = true
          · rw [hany] at h
            simp only [↓reduceIte] at h
            exact Or.inl ((Except.ok.injEq _ _).mp h).symm
          · have hanyF :
                (state.builderPqRegistrations heze).data.any
                  (fun x => x.pqData == request.pqData) = false :=
              Bool.eq_false_iff.mpr hany
            rw [hanyF] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases hslot :
                (state.builderPqRegistrations heze).data.findFinIdx?
                  (fun x => x.builderPubkey == request.builderPubkey) with
            | none =>
              rw [hslot] at h
              dsimp only at h
              exact Or.inr ⟨hanyF, Or.inl ((Except.ok.injEq _ _).mp h).symm⟩
            | some found =>
              rw [hslot] at h
              dsimp only at h
              exact Or.inr ⟨hanyF, Or.inr ⟨found, rfl, ((Except.ok.injEq _ _).mp h).symm⟩⟩
        · have haddrF :
              ((state.builders gloas).data[pos].executionAddress ==
                request.sourceAddress) = false :=
            Bool.eq_false_iff.mpr haddr
          rw [haddrF] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact Or.inl ((Except.ok.injEq _ _).mp h).symm
      · have hexitF :
            ((state.builders gloas).data[pos].withdrawableEpoch == FAR_FUTURE_EPOCH) = false :=
          Bool.eq_false_iff.mpr hexit
        rw [hexitF] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact Or.inl ((Except.ok.injEq _ _).mp h).symm

/-- An entry other than the replaced one stays in the updated array. -/
private theorem mem_set_of_ne {α : Type} {xs : Array α} {i : Nat} {hi : i < xs.size} {v a : α}
    (mem : a ∈ xs) (ne : a ≠ xs[i]) : a ∈ xs.set i v hi := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp mem
  have hij : i ≠ j := fun same => ne (by subst same; rfl)
  exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, Array.getElem_set_ne hi hj hij⟩

/-- A registration that a validator request writes: the data of the request, for its validator.

Its key finds that validator first, which has not started to exit.

The execution credentials of the validator name the source address of the request.

The check that no other validator holds the key is in the distinct keys above. -/
def ValidatorPqRegistrationFrom (state : BeaconState preset fork)
    (request : ValidatorPQRegistrationRequest) (registration : ValidatorPQRegistration) : Prop :=
  registration.pqData = request.pqData ∧
    (findValidatorByPubkey state request.validatorPubkey).map (·.val) =
      some registration.validatorIndex.toNat ∧
    ∃ validator, state.validators.data[registration.validatorIndex.toNat]? = some validator ∧
      validator.exitEpoch = FAR_FUTURE_EPOCH ∧ hasExecutionWithdrawalCredential validator = true ∧
      credentialAddress validator.withdrawalCredentials = request.sourceAddress

/-- With the same validator registry, a public key finds the same position. -/
private theorem findValidatorByPubkey_val_of_validators_eq {s u : BeaconState preset fork}
    (h : u.validators = s.validators) (key : Cryptography.Bls.BLSPubkey) :
    (findValidatorByPubkey u key).map Fin.val = (findValidatorByPubkey s key).map Fin.val := by
  unfold findValidatorByPubkey
  cases hv : s.validators
  rw [h, hv]

/-- A registration that a request writes reads only the validators of the state. -/
private theorem ValidatorPqRegistrationFrom.of_validators_eq {s u : BeaconState preset fork}
    (same : u.validators = s.validators) {request : ValidatorPQRegistrationRequest}
    {registration : ValidatorPQRegistration}
    (written : ValidatorPqRegistrationFrom u request registration) :
    ValidatorPqRegistrationFrom s request registration := by
  obtain ⟨data, found, validator, at_, exit, execution, source⟩ := written
  refine ⟨data, (findValidatorByPubkey_val_of_validators_eq same _).symm.trans found, validator,
    ?_, exit, execution, source⟩
  rw [← same]
  exact at_

/-- A validator PQ registration request writes only the registration of its validator.

Each registration after it was there before, or is the one the request writes.

Each registration before it stays, unless it is the one of that validator. -/
theorem processValidatorPqRegistrationRequest_provenance {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    (∀ e ∈ (after.validatorPqRegistrations heze).data,
        e ∈ (state.validatorPqRegistrations heze).data ∨
          ValidatorPqRegistrationFrom state request e) ∧
      (∀ e ∈ (state.validatorPqRegistrations heze).data,
        e ∈ (after.validatorPqRegistrations heze).data ∨
          (findValidatorByPubkey state request.validatorPubkey).map (·.val) =
            some e.validatorIndex.toNat) := by
  rcases processValidatorPqRegistrationRequest_cases computed with
    rfl | ⟨pos, index, found, hidx, exit, execution, source, written⟩
  · exact ⟨fun _ he => .inl he, fun _ he => .inl he⟩
  have hidxNat : index.toNat = pos.val := (Uint64.ofNatChecked_ok_iff.mp hidx).2
  -- The written registration is the one of the validator that the key finds.
  have from_ : ValidatorPqRegistrationFrom state request
      ⟨index, request.pqData, index, request.sweepThreshold, state.slot⟩ :=
    ⟨rfl, by rw [found, hidxNat]; rfl, state.validators.data[pos],
      by rw [hidxNat]; exact Array.getElem?_eq_getElem pos.isLt, exit, execution, source⟩
  rcases written with rfl | ⟨f, slot, rfl⟩
  · refine ⟨fun e he => ?_, fun e he => .inl (Array.mem_push.mpr (.inl he))⟩
    rcases Array.mem_push.mp he with he | rfl
    · exact .inl he
    · exact .inr from_
  · refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases Array.mem_or_eq_of_mem_set (xs := (state.validatorPqRegistrations heze).data)
          (w := f.isLt) he with he | rfl
      · exact .inl he
      · exact .inr from_
    -- Only the registration that the new one replaces goes, and it is the one of the validator.
    · by_cases replaced : e = (state.validatorPqRegistrations heze).data[f]
      · have owner : (state.validatorPqRegistrations heze).data[f].validatorIndex = index :=
          beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp slot).1
        refine .inr ?_
        rw [replaced, owner, found, hidxNat]
        rfl
      · exact .inl (mem_set_of_ne he replaced)

/-- A builder PQ registration request writes only the registration of its key.

Each registration after it was there before, or holds the key and the data of the request.

Each registration before it stays, unless it has the key of the request. -/
theorem processBuilderPqRegistrationRequest_provenance {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    (∀ e ∈ (after.builderPqRegistrations heze).data,
        e ∈ (state.builderPqRegistrations heze).data ∨
          e = (⟨request.builderPubkey, request.pqData, state.slot⟩ : BuilderPQRegistration)) ∧
      (∀ e ∈ (state.builderPqRegistrations heze).data,
        e ∈ (after.builderPqRegistrations heze).data ∨
          e.builderPubkey = request.builderPubkey) := by
  rcases processBuilderPqRegistrationRequest_cases computed with rfl | ⟨-, rfl | ⟨f, slot, rfl⟩⟩
  · exact ⟨fun _ he => .inl he, fun _ he => .inl he⟩
  · refine ⟨fun e he => ?_, fun e he => .inl (Array.mem_push.mpr (.inl he))⟩
    rcases Array.mem_push.mp he with he | rfl
    · exact .inl he
    · exact .inr rfl
  · refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases Array.mem_or_eq_of_mem_set (xs := (state.builderPqRegistrations heze).data)
          (w := f.isLt) he with he | rfl
      · exact .inl he
      · exact .inr rfl
    -- Only the registration that the new one replaces goes, and it has the key of the request.
    · by_cases replaced : e = (state.builderPqRegistrations heze).data[f]
      · refine .inr ?_
        rw [replaced]
        exact beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp slot).1
      · exact .inl (mem_set_of_ne he replaced)

/-- The validator PQ registration requests of a list write only the registrations they name.

They keep the validators and the builder registrations. -/
private theorem foldlM_processValidatorPqRegistrationRequest_provenance
    {heze : .hegota ≤ fork ∧ fork < .pq} {requests : List ValidatorPQRegistrationRequest}
    (computed : requests.foldlM (processValidatorPqRegistrationRequest · heze ·) state =
      .ok after) :
    after.slot = state.slot ∧ after.validators = state.validators ∧
      after.builderPqRegistrations = state.builderPqRegistrations ∧
      (∀ e ∈ (after.validatorPqRegistrations heze).data,
        e ∈ (state.validatorPqRegistrations heze).data ∨
          ∃ r ∈ requests, ValidatorPqRegistrationFrom state r e) ∧
      (∀ e ∈ (state.validatorPqRegistrations heze).data,
        e ∈ (after.validatorPqRegistrations heze).data ∨
          ∃ r ∈ requests, (findValidatorByPubkey state r.validatorPubkey).map (·.val) =
            some e.validatorIndex.toNat) := by
  refine foldlM_ok_invariant_of_mem (fun t : BeaconState preset fork =>
    t.slot = state.slot ∧ t.validators = state.validators ∧
      t.builderPqRegistrations = state.builderPqRegistrations ∧
      (∀ e ∈ (t.validatorPqRegistrations heze).data,
        e ∈ (state.validatorPqRegistrations heze).data ∨
          ∃ r ∈ requests, ValidatorPqRegistrationFrom state r e) ∧
      (∀ e ∈ (state.validatorPqRegistrations heze).data,
        e ∈ (t.validatorPqRegistrations heze).data ∨
          ∃ r ∈ requests, (findValidatorByPubkey state r.validatorPubkey).map (·.val) =
            some e.validatorIndex.toNat))
    (fun s r t member held step => ?_)
    ⟨rfl, rfl, rfl, fun _ he => .inl he, fun _ he => .inl he⟩ computed
  obtain ⟨slot, same, builders, fresh, kept⟩ := held
  obtain ⟨stepFresh, stepKept⟩ := processValidatorPqRegistrationRequest_provenance step
  -- The request writes only the validator registrations.
  obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq step
  refine ⟨slot, same, builders, fun e he => ?_, fun e he => ?_⟩
  · rcases stepFresh e he with he | written
    · exact fresh e he
    · exact .inr ⟨r, member, written.of_validators_eq same⟩
  · rcases kept e he with he | named
    · rcases stepKept e he with he | found
      · exact .inl he
      · exact .inr ⟨r, member, (findValidatorByPubkey_val_of_validators_eq same _).symm.trans found⟩
    · exact .inr named

/-- The builder PQ registration requests of a list write only the registrations they name.

They keep the validator registrations. -/
private theorem foldlM_processBuilderPqRegistrationRequest_provenance
    {heze : .hegota ≤ fork ∧ fork < .pq} {requests : List BuilderPQRegistrationRequest}
    (computed : requests.foldlM (processBuilderPqRegistrationRequest · heze ·) state =
      .ok after) :
    after.validatorPqRegistrations = state.validatorPqRegistrations ∧
      (∀ e ∈ (after.builderPqRegistrations heze).data,
        e ∈ (state.builderPqRegistrations heze).data ∨
          ∃ r ∈ requests,
            e = (⟨r.builderPubkey, r.pqData, state.slot⟩ : BuilderPQRegistration)) ∧
      (∀ e ∈ (state.builderPqRegistrations heze).data,
        e ∈ (after.builderPqRegistrations heze).data ∨
          ∃ r ∈ requests, e.builderPubkey = r.builderPubkey) := by
  refine (foldlM_ok_invariant_of_mem (fun t : BeaconState preset fork =>
    t.slot = state.slot ∧
    t.validatorPqRegistrations = state.validatorPqRegistrations ∧
      (∀ e ∈ (t.builderPqRegistrations heze).data,
        e ∈ (state.builderPqRegistrations heze).data ∨
          ∃ r ∈ requests,
            e = (⟨r.builderPubkey, r.pqData, state.slot⟩ : BuilderPQRegistration)) ∧
      (∀ e ∈ (state.builderPqRegistrations heze).data,
        e ∈ (t.builderPqRegistrations heze).data ∨
          ∃ r ∈ requests, e.builderPubkey = r.builderPubkey))
    (fun s r t member held step => ?_)
    ⟨rfl, rfl, fun _ he => .inl he, fun _ he => .inl he⟩ computed).2
  obtain ⟨slot, validators, fresh, kept⟩ := held
  obtain ⟨stepFresh, stepKept⟩ := processBuilderPqRegistrationRequest_provenance step
  -- The request writes only the builder registrations, so the slot stays.
  obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq step
  refine ⟨slot, validators, fun e he => ?_, fun e he => ?_⟩
  · rcases stepFresh e he with he | written
    · exact fresh e he
    · exact .inr ⟨r, member, slot ▸ written⟩
  · rcases kept e he with he | named
    · rcases stepKept e he with he | same
      · exact .inl he
      · exact .inr ⟨r, member, same⟩
    · exact .inr named

/-- The PQ registration requests of a payload write only the registrations they name.

Each registration after them was there before, or one of them writes it.

Each registration before them stays, unless one of them names its validator or its builder key. -/
theorem processParentPqRegistrations_provenance {requests : ExecutionRequests preset fork}
    {heze : .hegota ≤ fork ∧ fork < .pq}
    (computed : processParentPqRegistrations state requests = .ok after) :
    (∀ e ∈ (after.validatorPqRegistrations heze).data,
        e ∈ (state.validatorPqRegistrations heze).data ∨
          ∃ r ∈ (requests.validatorPqRegistrations heze.1).data,
            ValidatorPqRegistrationFrom state r e) ∧
      (∀ e ∈ (state.validatorPqRegistrations heze).data,
        e ∈ (after.validatorPqRegistrations heze).data ∨
          ∃ r ∈ (requests.validatorPqRegistrations heze.1).data,
            (findValidatorByPubkey state r.validatorPubkey).map (·.val) =
              some e.validatorIndex.toNat) ∧
      (∀ e ∈ (after.builderPqRegistrations heze).data,
        e ∈ (state.builderPqRegistrations heze).data ∨
          ∃ r ∈ (requests.builderPqRegistrations heze.1).data,
            e = (⟨r.builderPubkey, r.pqData, state.slot⟩ : BuilderPQRegistration)) ∧
      (∀ e ∈ (state.builderPqRegistrations heze).data,
        e ∈ (after.builderPqRegistrations heze).data ∨
          ∃ r ∈ (requests.builderPqRegistrations heze.1).data,
            e.builderPubkey = r.builderPubkey) := by
  unfold processParentPqRegistrations at computed
  simp only [heze, and_self, ↓reduceDIte] at computed
  obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  obtain ⟨slot, -, kept, fresh, old⟩ :=
    foldlM_processValidatorPqRegistrationRequest_provenance validators
  obtain ⟨same, bfresh, bold⟩ := foldlM_processBuilderPqRegistrationRequest_provenance builders
  -- The builder requests keep the validator registrations, and the validator requests the others.
  rw [same]
  rw [kept] at bfresh bold
  rw [slot] at bfresh
  exact ⟨fun e he => (fresh e he).imp id fun ⟨r, hr, w⟩ => ⟨r, Array.mem_toList_iff.mp hr, w⟩,
    fun e he => (old e he).imp id fun ⟨r, hr, w⟩ => ⟨r, Array.mem_toList_iff.mp hr, w⟩,
    fun e he => (bfresh e he).imp id fun ⟨r, hr, w⟩ => ⟨r, Array.mem_toList_iff.mp hr, w⟩,
    fun e he => (bold e he).imp id fun ⟨r, hr, w⟩ => ⟨r, Array.mem_toList_iff.mp hr, w⟩⟩

/-! ## The key and the VRF root in the PQ data -/

/-- The PQ key of a key followed by the rest of the PQ data is that key. -/
theorem pqKey_append {m : Nat} (key : Bytes36) (rest : Vector UInt8 m) :
    pqKey (key ++ rest) (by omega) = key := by
  ext i inside
  simp only [pqKey, Vector.getElem_ofFn]
  exact (Vector.getElem_append_left' inside rest).symm

/-- The VRF root of a 40-byte key slot, a root, then 4 more bytes, is that root. -/
theorem pqVrfRoot_append (keySlot : Bytes40) (root : Cryptography.Vrf.VRFRoot)
    (tail : Vector UInt8 4) : pqVrfRoot (keySlot ++ (root ++ tail)) = root := by
  ext i inside
  simp only [pqVrfRoot, Vector.getElem_ofFn, Nat.add_comm 40 i]
  -- Byte `40 + i` is byte `i` of the rest, which is in the root.
  rw [← Vector.getElem_append_right' keySlot (by omega : i < 36 + 4)]
  exact (Vector.getElem_append_left' inside tail).symm

/-- A builder PQ registration request changes the registration at one position at most.

The registration it writes there holds PQ data that no registration held before. -/
theorem processBuilderPqRegistrationRequest_exists_getElem?_eq {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    (step : processBuilderPqRegistrationRequest state heze request = .ok after) :
    ∃ k : Nat, (∀ n, n ≠ k → (after.builderPqRegistrations heze).data[n]? =
        (state.builderPqRegistrations heze).data[n]?) ∧
      ((after.builderPqRegistrations heze).data[k]? =
          (state.builderPqRegistrations heze).data[k]? ∨
        ∃ e : BuilderPQRegistration, (after.builderPqRegistrations heze).data[k]? = some e ∧
          ∀ x ∈ (state.builderPqRegistrations heze).data, x.pqData ≠ e.pqData) := by
  rcases processBuilderPqRegistrationRequest_cases step with rfl | ⟨absent, rfl | ⟨f, -, rfl⟩⟩
  · exact ⟨0, fun _ _ => rfl, .inl rfl⟩
  -- The data of the request is new, since no registration has it.
  all_goals
    have fresh : ∀ x ∈ (state.builderPqRegistrations heze).data, x.pqData ≠ request.pqData :=
      fun x mem same => by
        rw [Array.any_eq_false] at absent
        obtain ⟨n, inside, rfl⟩ := Array.mem_iff_getElem.mp mem
        exact absent n inside (by simp [same])
  · refine ⟨(state.builderPqRegistrations heze).data.size, fun n other => ?_,
      .inr ⟨⟨request.builderPubkey, request.pqData, state.slot⟩, by simp, fresh⟩⟩
    simp [Array.getElem?_push, other]
  · refine ⟨f, fun n other => ?_,
      .inr ⟨⟨request.builderPubkey, request.pqData, state.slot⟩, by simp, fresh⟩⟩
    simp [Ne.symm other]

/-- Two builder PQ registration requests cannot exchange the different PQ data of two registrations.

The first writes at one position at most, and only PQ data that no registration held before.

So it cannot give one of the two positions the PQ data of the other.

The second changes at most one of them, so the other keeps what the first left there. -/
theorem processBuilderPqRegistrationRequest_twice_not_swap {mid : BeaconState preset fork}
    {heze : .hegota ≤ fork ∧ fork < .pq} {first second : BuilderPQRegistrationRequest}
    {i j : Nat} {a b : BuilderPQRegistration}
    (atI : (state.builderPqRegistrations heze).data[i]? = some a)
    (atJ : (state.builderPqRegistrations heze).data[j]? = some b)
    (apart : a.pqData ≠ b.pqData)
    (step₁ : processBuilderPqRegistrationRequest state heze first = .ok mid)
    (step₂ : processBuilderPqRegistrationRequest mid heze second = .ok after) :
    ¬((after.builderPqRegistrations heze).data[i]?.map (·.pqData) = some b.pqData ∧
      (after.builderPqRegistrations heze).data[j]?.map (·.pqData) = some a.pqData) := by
  rintro ⟨endI, endJ⟩
  obtain ⟨eI, hI, dI⟩ := Option.map_eq_some_iff.mp endI
  obtain ⟨eJ, hJ, dJ⟩ := Option.map_eq_some_iff.mp endJ
  obtain ⟨k₁, kept₁, fresh₁⟩ := processBuilderPqRegistrationRequest_exists_getElem?_eq step₁
  obtain ⟨k₂, kept₂, -⟩ := processBuilderPqRegistrationRequest_exists_getElem?_eq step₂
  -- After the first request, a position holds its old registration or new data.
  have moved : ∀ (n : Nat) (e : BuilderPQRegistration),
      (mid.builderPqRegistrations heze).data[n]? = some e →
      (state.builderPqRegistrations heze).data[n]? = some e ∨
        ∀ x ∈ (state.builderPqRegistrations heze).data, x.pqData ≠ e.pqData := by
    intro n e h
    by_cases here : n = k₁
    · subst here
      rcases fresh₁ with same | ⟨e', written, fresh⟩
      · exact .inl (same ▸ h)
      · rw [written, Option.some.injEq] at h
        exact .inr (h ▸ fresh)
    · exact .inl (kept₁ n here ▸ h)
  by_cases changed : i = k₂
  -- The second request may change position `i`, so position `j` holds what the first left there.
  · have other : j ≠ k₂ := by
      rintro rfl
      rw [changed, atJ, Option.some.injEq] at atI
      exact apart (by rw [atI])
    rw [kept₂ j other] at hJ
    rcases moved j eJ hJ with same | fresh
    · exact apart (by rw [atJ, Option.some.injEq] at same; rw [← dJ, ← same])
    · exact fresh a (Array.mem_of_getElem? atI) dJ.symm
  -- Otherwise position `i` holds what the first request left there.
  · rw [kept₂ i changed] at hI
    rcases moved i eI hI with same | fresh
    · exact apart (by rw [atI, Option.some.injEq] at same; rw [← dI, ← same])
    · exact fresh b (Array.mem_of_getElem? atJ) dI.symm

/-- A builder PQ registration request that counts writes over the registration of its key.

It counts when its builder has not started to exit, its address sent it, and its data is new. -/
private theorem processBuilderPqRegistrationRequest_of_counts {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    {position : Fin (state.builders (Nat.le_trans (by decide) heze.1)).data.size} {slot : Nat}
    (found : findBuilderByPubkey state (Nat.le_trans (by decide) heze.1) request.builderPubkey =
      some position)
    (fits : position.val < 2 ^ 64)
    (active : (state.builders (Nat.le_trans (by decide) heze.1)).data[position].withdrawableEpoch =
      FAR_FUTURE_EPOCH)
    (sent : (state.builders (Nat.le_trans (by decide) heze.1)).data[position].executionAddress =
      request.sourceAddress)
    (fresh : (state.builderPqRegistrations heze).data.any (·.pqData == request.pqData) = false)
    (owner : (state.builderPqRegistrations heze).data.findIdx?
      (·.builderPubkey == request.builderPubkey) = some slot) :
    processBuilderPqRegistrationRequest state heze request = .ok { state with
      builderPqRegistrations := fun _ => ⟨(state.builderPqRegistrations heze).data.setIfInBounds
        slot ⟨request.builderPubkey, request.pqData, state.slot⟩⟩ } := by
  unfold processBuilderPqRegistrationRequest
  simp only [found, Uint64.ofNatChecked_of_lt fits, liftAccessor, liftArith, Except.mapError,
    bind, Except.bind, pure, Except.pure, active, sent, beq_self_eq_true, fresh, ite_true,
    Bool.false_eq_true, ite_false]
  -- The registration of the key is at the position that the search returns.
  split
  next found' located =>
    have same : found'.val = slot := by
      simpa [Array.findIdx?_eq_map_findFinIdx?_val, located] using owner
    simp [Array.setIfInBounds, ← same, found'.isLt]
  next missing =>
    simp [Array.findIdx?_eq_map_findFinIdx?_val, missing] at owner

/-- Three builder PQ registration requests can exchange the PQ data of two builders.

Builder `A` first takes data `c` that no registration holds.

Builder `B` then takes the data `a` that `A` held at first, and `A` takes the data `b` of `B`.

So the bound of two requests above is sharp. -/
theorem processBuilderPqRegistrationRequest_thrice_swap {heze : .hegota ≤ fork ∧ fork < .pq}
    {pA pB : Cryptography.Bls.BLSPubkey} {a b c : Bytes40} {sA sB : Slot}
    {addrA addrB : ExecutionAddress}
    {iA iB : Fin (state.builders (Nat.le_trans (by decide) heze.1)).data.size}
    (foundA : findBuilderByPubkey state (Nat.le_trans (by decide) heze.1) pA = some iA)
    (foundB : findBuilderByPubkey state (Nat.le_trans (by decide) heze.1) pB = some iB)
    (fitsA : iA.val < 2 ^ 64) (fitsB : iB.val < 2 ^ 64)
    (activeA : (state.builders (Nat.le_trans (by decide) heze.1)).data[iA].withdrawableEpoch =
      FAR_FUTURE_EPOCH)
    (activeB : (state.builders (Nat.le_trans (by decide) heze.1)).data[iB].withdrawableEpoch =
      FAR_FUTURE_EPOCH)
    (sentA : (state.builders (Nat.le_trans (by decide) heze.1)).data[iA].executionAddress = addrA)
    (sentB : (state.builders (Nat.le_trans (by decide) heze.1)).data[iB].executionAddress = addrB)
    (keys : pA ≠ pB) (apart : a ≠ b) (newA : c ≠ a) (newB : c ≠ b)
    (registered : (state.builderPqRegistrations heze).data = #[⟨pA, a, sA⟩, ⟨pB, b, sB⟩]) :
    ∃ first second third : BeaconState preset fork,
      processBuilderPqRegistrationRequest state heze ⟨addrA, pA, c⟩ = .ok first ∧
      processBuilderPqRegistrationRequest first heze ⟨addrB, pB, a⟩ = .ok second ∧
      processBuilderPqRegistrationRequest second heze ⟨addrA, pA, b⟩ = .ok third ∧
      (third.builderPqRegistrations heze).data =
        #[⟨pA, b, state.slot⟩, ⟨pB, a, state.slot⟩] := by
  -- The registration of `A` is first and that of `B` second, whatever their data and slots.
  have ownA : ∀ (x y : Bytes40) (s t : Slot),
      (#[⟨pA, x, s⟩, ⟨pB, y, t⟩] : Array BuilderPQRegistration).findIdx?
        (·.builderPubkey == pA) = some 0 := fun _ _ _ _ => by simp [List.findIdx?_cons]
  have ownB : ∀ (x y : Bytes40) (s t : Slot),
      (#[⟨pA, x, s⟩, ⟨pB, y, t⟩] : Array BuilderPQRegistration).findIdx?
        (·.builderPubkey == pB) = some 1 := fun _ _ _ _ => by simp [List.findIdx?_cons, keys]
  have step₁ := processBuilderPqRegistrationRequest_of_counts (request := ⟨addrA, pA, c⟩)
    foundA fitsA activeA sentA (by simp [registered, Ne.symm newA, Ne.symm newB])
    (by rw [registered]; exact ownA a b sA sB)
  rw [registered] at step₁
  -- Each request writes over the registration of its builder, at the slot of the state.
  have step₂ := processBuilderPqRegistrationRequest_of_counts (heze := heze)
    (request := ⟨addrB, pB, a⟩)
    (state := { state with
      builderPqRegistrations := fun _ => ⟨#[⟨pA, c, state.slot⟩, ⟨pB, b, sB⟩]⟩ })
    foundB fitsB activeB sentB (by simp [newA, Ne.symm apart]) (ownB c b state.slot sB)
  have step₃ := processBuilderPqRegistrationRequest_of_counts (heze := heze)
    (request := ⟨addrA, pA, b⟩)
    (state := { state with
      builderPqRegistrations := fun _ => ⟨#[⟨pA, c, state.slot⟩, ⟨pB, a, state.slot⟩]⟩ })
    foundA fitsA activeA sentA (by simp [newB, apart]) (ownA c a state.slot state.slot)
  exact ⟨_, _, _, step₁, step₂, step₃, rfl⟩

end EthLib.Consensus
