module

public import EthLib.Consensus.Transition.ParentPayload
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import Mathlib.Data.List.Nodup

/-!
# Proofs: the PQ registration requests

A PQ registration request that succeeds writes only the registrations of its kind.

So the PQ registration requests of a payload write only the two lists of registrations.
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
  exact distinct.set (key_not_mem fresh)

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
  · have equal : j = found.val := (List.Nodup.getElem_inj_iff owners
      (i := j) (j := found.val) (hi := by simpa using inside) (hj := by simp)).mp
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

/-- A validator PQ registration request keeps the first 32 bytes of the registered data distinct.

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
  simp only [Array.toList_filter]
  exact distinct.sublist (List.filter_sublist.map keys)

/-- Removing the registration of a builder key keeps the data and the owners distinct. -/
theorem removeBuilderPqRegistration_nodup {heze : .hegota ≤ fork ∧ fork < .pq}
    {pubkey : Cryptography.Bls.BLSPubkey} {β : Type} {keys : BuilderPQRegistration → β}
    (distinct : ((state.builderPqRegistrations heze).data.toList.map keys).Nodup) :
    (((removeBuilderPqRegistration state pubkey).builderPqRegistrations heze).data.toList.map
      keys).Nodup := by
  simp only [Array.toList_filter]
  exact distinct.sublist (List.filter_sublist.map keys)

/-- The registrations from Heze hold distinct keys and distinct owners.

For validators the key is the first 32 bytes of the data, and for builders it is all of it. -/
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

/-! ## Payload provenance -/

/-- A validator PQ registration request keeps non-registration fields and builder registrations.

It either leaves the state unchanged, or appends or replaces one entry for its key. -/
private theorem processValidatorPqRegistrationRequest_cases {state next : BeaconState preset fork}
    {heze : .hegota ≤ fork ∧ fork < .pq} {request : ValidatorPQRegistrationRequest}
    (h : processValidatorPqRegistrationRequest state heze request = .ok next) :
    next = state ∨
      (next.validators = state.validators ∧ next.builders = state.builders ∧
        next.builderPqRegistrations = state.builderPqRegistrations ∧
        ∃ (pos : Fin state.validators.data.size) (index : ValidatorIndex),
          findValidatorByPubkey state request.validatorPubkey = some pos ∧
            Uint64.ofNatChecked pos.val = .ok index ∧
              (next.validatorPqRegistrations =
                  (fun _ => ⟨(state.validatorPqRegistrations heze).data.push
                    (⟨index, request.pqData⟩ : ValidatorPQRegistration)⟩) ∨
                ∃ f : Fin (state.validatorPqRegistrations heze).data.size,
                  (state.validatorPqRegistrations heze).data.findFinIdx?
                      (fun x => x.validatorIndex == index) = some f ∧
                    next.validatorPqRegistrations =
                      (fun _ => ⟨(state.validatorPqRegistrations heze).data.set f
                        (⟨index, request.pqData⟩ : ValidatorPQRegistration)⟩))) := by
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
                exact Or.inr
                  ⟨by rw [← (Except.ok.injEq _ _).mp h],
                    by rw [← (Except.ok.injEq _ _).mp h],
                    by rw [← (Except.ok.injEq _ _).mp h], pos, validatorIndex, rfl, hidx,
                    Or.inl (by rw [← (Except.ok.injEq _ _).mp h])⟩
              | some found =>
                rw [hslot] at h
                dsimp only at h
                exact Or.inr
                  ⟨by rw [← (Except.ok.injEq _ _).mp h],
                    by rw [← (Except.ok.injEq _ _).mp h],
                    by rw [← (Except.ok.injEq _ _).mp h], pos, validatorIndex, rfl, hidx,
                    Or.inr ⟨found, hslot, by rw [← (Except.ok.injEq _ _).mp h]⟩⟩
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

/-- A builder PQ registration request either keeps the state or appends or replaces one entry. -/
private theorem processBuilderPqRegistrationRequest_cases {state next : BeaconState preset fork}
    {heze : .hegota ≤ fork ∧ fork < .pq} {request : BuilderPQRegistrationRequest}
    (h : processBuilderPqRegistrationRequest state heze request = .ok next) :
    next = state ∨
      (next.validators = state.validators ∧ next.builders = state.builders ∧
        next.validatorPqRegistrations = state.validatorPqRegistrations ∧
        (next.builderPqRegistrations =
            (fun _ => ⟨(state.builderPqRegistrations heze).data.push
              (⟨request.builderPubkey, request.pqData⟩ : BuilderPQRegistration)⟩) ∨
          ∃ f : Fin (state.builderPqRegistrations heze).data.size,
            (state.builderPqRegistrations heze).data.findFinIdx?
                (fun x => x.builderPubkey == request.builderPubkey) = some f ∧
              next.builderPqRegistrations =
                (fun _ => ⟨(state.builderPqRegistrations heze).data.set f
                  (⟨request.builderPubkey, request.pqData⟩ : BuilderPQRegistration)⟩))) := by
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
              exact Or.inr
                ⟨by rw [← (Except.ok.injEq _ _).mp h],
                  by rw [← (Except.ok.injEq _ _).mp h],
                  by rw [← (Except.ok.injEq _ _).mp h],
                  Or.inl (by rw [← (Except.ok.injEq _ _).mp h])⟩
            | some found =>
              rw [hslot] at h
              dsimp only at h
              exact Or.inr
                ⟨by rw [← (Except.ok.injEq _ _).mp h],
                  by rw [← (Except.ok.injEq _ _).mp h],
                  by rw [← (Except.ok.injEq _ _).mp h],
                  Or.inr ⟨found, rfl, by rw [← (Except.ok.injEq _ _).mp h]⟩⟩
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

/-- An element other than the replaced entry stays in the updated list. -/
private theorem mem_set_of_mem_of_ne {α : Type} (l : List α) {i : Nat} (hi : i < l.length)
    {v a : α} (hmem : a ∈ l) (hne : a ≠ l[i]) : a ∈ l.set i v := by
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
  have hji : j ≠ i := by
    intro h
    subst h
    exact hne hje.symm
  rw [List.mem_iff_getElem]
  refine ⟨j, ?_, ?_⟩
  · rw [List.length_set]; exact hj
  · rw [List.getElem_set (by rw [List.length_set]; exact hj)]
    rw [ite_eq_right (Ne.symm hji)]
    exact hje

/-- A validator PQ registration request changes validator registrations only for its named key. -/
theorem processValidatorPqRegistrationRequest_provenance {state next : BeaconState preset fork}
    {heze : .hegota ≤ fork ∧ fork < .pq} {request : ValidatorPQRegistrationRequest}
    (h : processValidatorPqRegistrationRequest state heze request = .ok next) :
    next.validators = state.validators ∧ next.builders = state.builders ∧
      next.builderPqRegistrations = state.builderPqRegistrations ∧
      (∀ e ∈ (next.validatorPqRegistrations heze).data,
          e ∈ (state.validatorPqRegistrations heze).data ∨
          (e.pqData = request.pqData ∧
            (findValidatorByPubkey state request.validatorPubkey).map (·.val) =
              some e.validatorIndex.toNat)) ∧
      (∀ e ∈ (state.validatorPqRegistrations heze).data,
          e ∈ (next.validatorPqRegistrations heze).data ∨
          (findValidatorByPubkey state request.validatorPubkey).map (·.val) =
            some e.validatorIndex.toNat) := by
  rcases processValidatorPqRegistrationRequest_cases h with
    hnext | ⟨hv, hb, hbr, pos, index, hfind, hidx, hpush | hset⟩
  · rw [hnext]
    exact ⟨rfl, rfl, rfl, (fun _ he => Or.inl he), (fun _ he => Or.inl he)⟩
  · refine ⟨hv, hb, hbr, ?_, ?_⟩
    · rw [hpush]
      intro e he
      rw [Array.mem_push] at he
      rcases he with he | rfl
      · exact Or.inl he
      · exact Or.inr
          ⟨rfl, by rw [hfind]; exact congrArg some (Uint64.ofNatChecked_ok_iff.mp hidx).2.symm⟩
    · rw [hpush]
      intro e he
      exact Or.inl (Array.mem_push.mpr (Or.inl he))
  · rcases hset with ⟨f, hslot, hset⟩
    refine ⟨hv, hb, hbr, ?_, ?_⟩
    · rw [hset]
      intro e he
      rcases Array.mem_or_eq_of_mem_set
          (xs := (state.validatorPqRegistrations heze).data) (i := (f : Nat)) (w := f.isLt)
          (b := (⟨index, request.pqData⟩ : ValidatorPQRegistration)) he with he | rfl
      · exact Or.inl he
      · exact Or.inr
          ⟨rfl, by rw [hfind]; exact congrArg some (Uint64.ofNatChecked_ok_iff.mp hidx).2.symm⟩
    · rw [hset]
      intro e he
      by_cases hin : e ∈ (state.validatorPqRegistrations heze).data.set (f : Nat)
          (⟨index, request.pqData⟩ : ValidatorPQRegistration) f.isLt
      · exact Or.inl hin
      · refine Or.inr ?_
        have hplace : e =
            ((state.validatorPqRegistrations heze).data.toList)[f.val] := by
          by_cases hne : e =
              ((state.validatorPqRegistrations heze).data.toList)[f.val]
          · exact hne
          · exfalso
            exact hin (Array.mem_toList_iff.mp (by
              rw [Array.toList_set]
              exact mem_set_of_mem_of_ne _ (by simp)
                (Array.mem_toList_iff.mpr he) hne))
        have hpred := (Array.findFinIdx?_eq_some_iff.mp hslot).1
        have hvi :
            (state.validatorPqRegistrations heze).data[f].validatorIndex = index :=
          beq_iff_eq.mp hpred
        have hei : e.validatorIndex = index := by
          rw [hplace]
          exact hvi
        rw [hei, hfind]
        exact congrArg some (Uint64.ofNatChecked_ok_iff.mp hidx).2.symm

/-- A builder PQ registration request changes builder registrations only for its named key. -/
theorem processBuilderPqRegistrationRequest_provenance {state next : BeaconState preset fork}
    {heze : .hegota ≤ fork ∧ fork < .pq} {request : BuilderPQRegistrationRequest}
    (h : processBuilderPqRegistrationRequest state heze request = .ok next) :
    next.validators = state.validators ∧ next.builders = state.builders ∧
      next.validatorPqRegistrations = state.validatorPqRegistrations ∧
      (∀ e ∈ (next.builderPqRegistrations heze).data,
          e ∈ (state.builderPqRegistrations heze).data ∨
          e = (⟨request.builderPubkey, request.pqData⟩ : BuilderPQRegistration)) ∧
      (∀ e ∈ (state.builderPqRegistrations heze).data,
          e ∈ (next.builderPqRegistrations heze).data ∨
          e.builderPubkey = request.builderPubkey) := by
  rcases processBuilderPqRegistrationRequest_cases h with hnext | ⟨hv, hb, hbr, hpush | hset⟩
  · rw [hnext]
    exact ⟨rfl, rfl, rfl, (fun _ he => Or.inl he), (fun _ he => Or.inl he)⟩
  · refine ⟨hv, hb, hbr, ?_, ?_⟩
    · rw [hpush]
      intro e he
      rw [Array.mem_push] at he
      rcases he with he | rfl
      · exact Or.inl he
      · exact Or.inr rfl
    · rw [hpush]
      intro e he
      exact Or.inl (Array.mem_push.mpr (Or.inl he))
  · rcases hset with ⟨f, hslot, hset⟩
    refine ⟨hv, hb, hbr, ?_, ?_⟩
    · rw [hset]
      intro e he
      rcases Array.mem_or_eq_of_mem_set
          (xs := (state.builderPqRegistrations heze).data) (i := (f : Nat)) (w := f.isLt)
          (b := (⟨request.builderPubkey, request.pqData⟩ : BuilderPQRegistration)) he with
        he | rfl
      · exact Or.inl he
      · exact Or.inr rfl
    · rw [hset]
      intro e he
      by_cases hin : e ∈ (state.builderPqRegistrations heze).data.set (f : Nat)
          (⟨request.builderPubkey, request.pqData⟩ : BuilderPQRegistration) f.isLt
      · exact Or.inl hin
      · refine Or.inr ?_
        have hplace : e =
            ((state.builderPqRegistrations heze).data.toList)[f.val] := by
          by_cases hne : e =
              ((state.builderPqRegistrations heze).data.toList)[f.val]
          · exact hne
          · exfalso
            exact hin (Array.mem_toList_iff.mp (by
              rw [Array.toList_set]
              exact mem_set_of_mem_of_ne _ (by simp)
                (Array.mem_toList_iff.mpr he) hne))
        have hpred := (Array.findFinIdx?_eq_some_iff.mp hslot).1
        rw [hplace]
        exact beq_iff_eq.mp hpred

/-- With the same validator registry, a public key names the same position. -/
private theorem findValidatorByPubkey_val_of_validators_eq {fork : Base.Fork}
    {s u : BeaconState preset fork} (h : u.validators = s.validators)
    (key : Cryptography.Bls.BLSPubkey) :
    (findValidatorByPubkey u key).map Fin.val = (findValidatorByPubkey s key).map Fin.val := by
  unfold findValidatorByPubkey
  cases hv : s.validators
  rw [h, hv]

/-- A fold of validator PQ registration requests writes only entries named by its requests. -/
private theorem fold_validator_provenance (heze : .hegota ≤ fork ∧ fork < .pq) :
    ∀ (requests : List ValidatorPQRegistrationRequest) {s t : BeaconState preset fork},
      requests.foldlM (processValidatorPqRegistrationRequest · heze ·) s = .ok t →
      t.validators = s.validators ∧ t.builders = s.builders ∧
        t.builderPqRegistrations = s.builderPqRegistrations ∧
        (∀ e ∈ (t.validatorPqRegistrations heze).data,
            e ∈ (s.validatorPqRegistrations heze).data ∨
            ∃ r ∈ requests, e.pqData = r.pqData ∧
              (findValidatorByPubkey s r.validatorPubkey).map (·.val) =
                some e.validatorIndex.toNat) ∧
        (∀ e ∈ (s.validatorPqRegistrations heze).data,
            e ∈ (t.validatorPqRegistrations heze).data ∨
            ∃ r ∈ requests,
              (findValidatorByPubkey s r.validatorPubkey).map (·.val) =
                some e.validatorIndex.toNat)
  | [], s, t, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, (fun _ he => Or.inl he), (fun _ he => Or.inl he)⟩
  | r :: rest, s, t, h => by
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨mid, hstep, hrest⟩ := h
    obtain ⟨hval, hbld, hbr, hnew, hold⟩ := fold_validator_provenance heze rest hrest
    obtain ⟨sv, sb, sbr, snew, sold⟩ := processValidatorPqRegistrationRequest_provenance hstep
    have hsame : ∀ key, (findValidatorByPubkey mid key).map Fin.val =
        (findValidatorByPubkey s key).map Fin.val :=
      fun key => findValidatorByPubkey_val_of_validators_eq sv key
    refine ⟨hval.trans sv, hbld.trans sb, hbr.trans sbr, ?_, ?_⟩
    · intro e he
      rcases hnew e he with he | ⟨q, hq, hd, hf⟩
      · rcases snew e he with he | ⟨hd, hf⟩
        · exact Or.inl he
        · exact Or.inr ⟨r, List.mem_cons_self, hd, hf⟩
      · rw [hsame q.validatorPubkey] at hf
        exact Or.inr ⟨q, List.mem_cons_of_mem r hq, hd, hf⟩
    · intro e he
      rcases sold e he with he | hf
      · rcases hold e he with he | ⟨q, hq, hf⟩
        · exact Or.inl he
        · rw [hsame q.validatorPubkey] at hf
          exact Or.inr ⟨q, List.mem_cons_of_mem r hq, hf⟩
      · exact Or.inr ⟨r, List.mem_cons_self, hf⟩

/-- A fold of builder PQ registration requests writes only entries named by its requests. -/
private theorem fold_builder_provenance (heze : .hegota ≤ fork ∧ fork < .pq) :
    ∀ (requests : List BuilderPQRegistrationRequest) {s t : BeaconState preset fork},
      requests.foldlM (processBuilderPqRegistrationRequest · heze ·) s = .ok t →
      t.validators = s.validators ∧ t.builders = s.builders ∧
        t.validatorPqRegistrations = s.validatorPqRegistrations ∧
        (∀ e ∈ (t.builderPqRegistrations heze).data,
            e ∈ (s.builderPqRegistrations heze).data ∨
            ∃ r ∈ requests, e = (⟨r.builderPubkey, r.pqData⟩ : BuilderPQRegistration)) ∧
        (∀ e ∈ (s.builderPqRegistrations heze).data,
            e ∈ (t.builderPqRegistrations heze).data ∨
            ∃ r ∈ requests, r.builderPubkey = e.builderPubkey)
  | [], s, t, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, (fun _ he => Or.inl he), (fun _ he => Or.inl he)⟩
  | r :: rest, s, t, h => by
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨mid, hstep, hrest⟩ := h
    obtain ⟨hval, hbld, hbr, hnew, hold⟩ := fold_builder_provenance heze rest hrest
    obtain ⟨sv, sb, sbr, snew, sold⟩ := processBuilderPqRegistrationRequest_provenance hstep
    refine ⟨hval.trans sv, hbld.trans sb, hbr.trans sbr, ?_, ?_⟩
    · intro e he
      rcases hnew e he with he | ⟨q, hq, hqeq⟩
      · rcases snew e he with he | he
        · exact Or.inl he
        · exact Or.inr ⟨r, List.mem_cons_self, he⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem r hq, hqeq⟩
    · intro e he
      rcases sold e he with he | hf
      · rcases hold e he with he | ⟨q, hq, hf⟩
        · exact Or.inl he
        · exact Or.inr ⟨q, List.mem_cons_of_mem r hq, hf⟩
      · exact Or.inr ⟨r, List.mem_cons_self, hf.symm⟩

/-- Every PQ registration added or changed by a payload comes from a request naming its owner.

Any existing entry survives unless a request of the payload names its validator or builder key. -/
theorem processParentPqRegistrations_provenance {requests : ExecutionRequests preset fork}
    (heze : .hegota ≤ fork ∧ fork < .pq)
    (computed : processParentPqRegistrations state requests = .ok after) :
    (∀ e ∈ (after.validatorPqRegistrations heze).data,
        e ∈ (state.validatorPqRegistrations heze).data ∨
        ∃ r ∈ (requests.validatorPqRegistrations heze.1).data,
          e.pqData = r.pqData ∧
            (findValidatorByPubkey state r.validatorPubkey).map (·.val) =
              some e.validatorIndex.toNat) ∧
    (∀ e ∈ (state.validatorPqRegistrations heze).data,
        e ∈ (after.validatorPqRegistrations heze).data ∨
        ∃ r ∈ (requests.validatorPqRegistrations heze.1).data,
          (findValidatorByPubkey state r.validatorPubkey).map (·.val) =
            some e.validatorIndex.toNat) ∧
    (∀ e ∈ (after.builderPqRegistrations heze).data,
        e ∈ (state.builderPqRegistrations heze).data ∨
        ∃ r ∈ (requests.builderPqRegistrations heze.1).data,
          e = (⟨r.builderPubkey, r.pqData⟩ : BuilderPQRegistration)) ∧
    (∀ e ∈ (state.builderPqRegistrations heze).data,
        e ∈ (after.builderPqRegistrations heze).data ∨
        ∃ r ∈ (requests.builderPqRegistrations heze.1).data,
          r.builderPubkey = e.builderPubkey) := by
  unfold processParentPqRegistrations at computed
  simp only [heze, and_self, ↓reduceDIte] at computed
  obtain ⟨mid, hval, hbld⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at hval hbld
  obtain ⟨_, _, hbr, hnew, hold⟩ :=
    fold_validator_provenance heze (requests.validatorPqRegistrations heze.1).data.toList hval
  obtain ⟨_, _, bvr, bnew, bold⟩ :=
    fold_builder_provenance heze (requests.builderPqRegistrations heze.1).data.toList hbld
  have hsame : after.validatorPqRegistrations = mid.validatorPqRegistrations := bvr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    rw [hsame] at he
    rcases hnew e he with he | ⟨r, hr, hd, hf⟩
    · exact Or.inl he
    · exact Or.inr ⟨r, Array.mem_toList_iff.mp hr, hd, hf⟩
  · intro e he
    rcases hold e he with he | ⟨r, hr, hf⟩
    · exact Or.inl (by rw [hsame]; exact he)
    · exact Or.inr ⟨r, Array.mem_toList_iff.mp hr, hf⟩
  · intro e he
    rcases bnew e he with he | ⟨r, hr, hq⟩
    · exact Or.inl (by rw [hbr] at he; exact he)
    · exact Or.inr ⟨r, Array.mem_toList_iff.mp hr, hq⟩
  · intro e he
    rw [← hbr] at he
    rcases bold e he with he | ⟨r, hr, hf⟩
    · exact Or.inl he
    · exact Or.inr ⟨r, Array.mem_toList_iff.mp hr, hf⟩

end EthLib.Consensus
