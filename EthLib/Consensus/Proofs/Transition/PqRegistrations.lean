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

[EIP-8483]: https://github.com/ethereum/EIPs/blob/430e1563bfa9825a9b0d724d15a557196815e255/EIPS/eip-8483.md#replacing-instead-of-dropping-existing-registrations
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
  let values := list.toList.map keys
  have freshKey : keys item ∉ values := key_not_mem fresh
  change List.Pairwise (· ≠ ·) (values.set index (keys item))
  rw [List.pairwise_iff_getElem]
  intro i j hi hj order
  have hiBefore : i < values.length := by simpa using hi
  have hjBefore : j < values.length := by simpa using hj
  rw [List.getElem_set, List.getElem_set]
  by_cases left : index = i
  · have right : index ≠ j := by omega
    rw [ite_eq_left left, ite_eq_right right]
    exact fun equal => freshKey (equal.symm ▸ List.getElem_mem hjBefore)
  · by_cases right : index = j
    · rw [ite_eq_right left, ite_eq_left right]
      exact fun equal => freshKey (equal ▸ List.getElem_mem hiBefore)
    · rw [ite_eq_right left, ite_eq_right right]
      exact List.pairwise_iff_getElem.mp (show List.Pairwise (· ≠ ·) values from
        distinct) i j hiBefore hjBefore order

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
  · let indices := list.toList.map (·.validatorIndex)
    have hj : j < indices.length := by simpa [indices] using inside
    have hf : found.val < indices.length := by simp [indices]
    have sameOwner : indices[j]'hj = indices[found.val]'hf := by
      simpa [indices] using other.trans own.symm
    have distinct := List.pairwise_iff_getElem.mp
      (show List.Pairwise (· ≠ ·) indices from owners)
    have equal : j = found.val := by
      rcases Nat.lt_trichotomy j found.val with earlier | equal | later
      · exact (distinct j found.val hj hf earlier sameOwner).elim
      · exact equal
      · exact (distinct found.val j hf hj later sameOwner.symm).elim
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
  exact nodup_map_swapRemoveFirst distinct

/-- Removing the registration of a builder key keeps the data and the owners distinct. -/
theorem removeBuilderPqRegistration_nodup {heze : .hegota ≤ fork ∧ fork < .pq}
    {pubkey : Cryptography.Bls.BLSPubkey} {β : Type} {keys : BuilderPQRegistration → β}
    (distinct : ((state.builderPqRegistrations heze).data.toList.map keys).Nodup) :
    (((removeBuilderPqRegistration state pubkey).builderPqRegistrations heze).data.toList.map
      keys).Nodup := by
  exact nodup_map_swapRemoveFirst distinct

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
              ⟨(state.validatorPqRegistrations heze).data.push ⟨index, request.pqData⟩⟩ } ∨
            ∃ f : Fin (state.validatorPqRegistrations heze).data.size,
              (state.validatorPqRegistrations heze).data.findFinIdx?
                  (·.validatorIndex == index) = some f ∧
                after = { state with validatorPqRegistrations := fun _ =>
                  ⟨(state.validatorPqRegistrations heze).data.set f
                    ⟨index, request.pqData⟩⟩ }) := by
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
              ⟨request.builderPubkey, request.pqData⟩⟩ } ∨
          ∃ f : Fin (state.builderPqRegistrations heze).data.size,
            (state.builderPqRegistrations heze).data.findFinIdx?
                (·.builderPubkey == request.builderPubkey) = some f ∧
              after = { state with builderPqRegistrations := fun _ =>
                ⟨(state.builderPqRegistrations heze).data.set f
                  ⟨request.builderPubkey, request.pqData⟩⟩ }) := by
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
  have from_ : ValidatorPqRegistrationFrom state request ⟨index, request.pqData⟩ :=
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
          e = (⟨request.builderPubkey, request.pqData⟩ : BuilderPQRegistration)) ∧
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
    after.validators = state.validators ∧
      after.builderPqRegistrations = state.builderPqRegistrations ∧
      (∀ e ∈ (after.validatorPqRegistrations heze).data,
        e ∈ (state.validatorPqRegistrations heze).data ∨
          ∃ r ∈ requests, ValidatorPqRegistrationFrom state r e) ∧
      (∀ e ∈ (state.validatorPqRegistrations heze).data,
        e ∈ (after.validatorPqRegistrations heze).data ∨
          ∃ r ∈ requests, (findValidatorByPubkey state r.validatorPubkey).map (·.val) =
            some e.validatorIndex.toNat) := by
  refine foldlM_ok_invariant_of_mem (fun t : BeaconState preset fork =>
    t.validators = state.validators ∧
      t.builderPqRegistrations = state.builderPqRegistrations ∧
      (∀ e ∈ (t.validatorPqRegistrations heze).data,
        e ∈ (state.validatorPqRegistrations heze).data ∨
          ∃ r ∈ requests, ValidatorPqRegistrationFrom state r e) ∧
      (∀ e ∈ (state.validatorPqRegistrations heze).data,
        e ∈ (t.validatorPqRegistrations heze).data ∨
          ∃ r ∈ requests, (findValidatorByPubkey state r.validatorPubkey).map (·.val) =
            some e.validatorIndex.toNat))
    (fun s r t member held step => ?_)
    ⟨rfl, rfl, fun _ he => .inl he, fun _ he => .inl he⟩ computed
  obtain ⟨same, builders, fresh, kept⟩ := held
  obtain ⟨stepFresh, stepKept⟩ := processValidatorPqRegistrationRequest_provenance step
  -- The request writes only the validator registrations.
  obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq step
  refine ⟨same, builders, fun e he => ?_, fun e he => ?_⟩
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
          ∃ r ∈ requests, e = (⟨r.builderPubkey, r.pqData⟩ : BuilderPQRegistration)) ∧
      (∀ e ∈ (state.builderPqRegistrations heze).data,
        e ∈ (after.builderPqRegistrations heze).data ∨
          ∃ r ∈ requests, e.builderPubkey = r.builderPubkey) := by
  refine foldlM_ok_invariant_of_mem (fun t : BeaconState preset fork =>
    t.validatorPqRegistrations = state.validatorPqRegistrations ∧
      (∀ e ∈ (t.builderPqRegistrations heze).data,
        e ∈ (state.builderPqRegistrations heze).data ∨
          ∃ r ∈ requests, e = (⟨r.builderPubkey, r.pqData⟩ : BuilderPQRegistration)) ∧
      (∀ e ∈ (state.builderPqRegistrations heze).data,
        e ∈ (t.builderPqRegistrations heze).data ∨
          ∃ r ∈ requests, e.builderPubkey = r.builderPubkey))
    (fun s r t member held step => ?_)
    ⟨rfl, fun _ he => .inl he, fun _ he => .inl he⟩ computed
  obtain ⟨validators, fresh, kept⟩ := held
  obtain ⟨stepFresh, stepKept⟩ := processBuilderPqRegistrationRequest_provenance step
  -- The request writes only the builder registrations.
  obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq step
  refine ⟨validators, fun e he => ?_, fun e he => ?_⟩
  · rcases stepFresh e he with he | written
    · exact fresh e he
    · exact .inr ⟨r, member, written⟩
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
            e = (⟨r.builderPubkey, r.pqData⟩ : BuilderPQRegistration)) ∧
      (∀ e ∈ (state.builderPqRegistrations heze).data,
        e ∈ (after.builderPqRegistrations heze).data ∨
          ∃ r ∈ (requests.builderPqRegistrations heze.1).data,
            e.builderPubkey = r.builderPubkey) := by
  unfold processParentPqRegistrations at computed
  simp only [heze, and_self, ↓reduceDIte] at computed
  obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  obtain ⟨-, kept, fresh, old⟩ := foldlM_processValidatorPqRegistrationRequest_provenance validators
  obtain ⟨same, bfresh, bold⟩ := foldlM_processBuilderPqRegistrationRequest_provenance builders
  -- The builder requests keep the validator registrations, and the validator requests the others.
  rw [same]
  rw [kept] at bfresh bold
  exact ⟨fun e he => (fresh e he).imp id fun ⟨r, hr, w⟩ => ⟨r, Array.mem_toList_iff.mp hr, w⟩,
    fun e he => (old e he).imp id fun ⟨r, hr, w⟩ => ⟨r, Array.mem_toList_iff.mp hr, w⟩,
    fun e he => (bfresh e he).imp id fun ⟨r, hr, w⟩ => ⟨r, Array.mem_toList_iff.mp hr, w⟩,
    fun e he => (bold e he).imp id fun ⟨r, hr, w⟩ => ⟨r, Array.mem_toList_iff.mp hr, w⟩⟩

/-! ## The two halves of the PQ data -/

/-- The PQ key of a key followed by a root is that key. -/
theorem pqKey_append (key : Bytes32) (root : Root) : pqKey (key ++ root) = key := by
  ext i inside
  simp only [pqKey, Vector.getElem_ofFn]
  exact (Vector.getElem_append_left' inside root).symm

/-- The VRF root of a key followed by a root is that root. -/
theorem pqVrfRoot_append (key : Bytes32) (root : Root) : pqVrfRoot (key ++ root) = root := by
  ext i inside
  simp only [pqVrfRoot, Vector.getElem_ofFn, Nat.add_comm 32 i]
  exact (Vector.getElem_append_right' key inside).symm

/-- Any 64 bytes of PQ data are its PQ key, then its VRF root. -/
theorem pqKey_append_pqVrfRoot (pqData : Vector UInt8 64) :
    pqKey pqData ++ pqVrfRoot pqData = pqData := by
  ext i inside
  simp only [pqKey, pqVrfRoot, Vector.getElem_append, Vector.getElem_ofFn]
  split
  · rfl
  · congr 1
    omega

/-- One row changes to a value absent from both rows before the write. -/
private def BuilderDataMove {Data : Type} (before after : Data × Data) : Prop :=
  (after.2 = before.2 ∧ after.1 ≠ before.1 ∧ after.1 ≠ before.2) ∨
  (after.1 = before.1 ∧ after.2 ≠ before.1 ∧ after.2 ≠ before.2)

private theorem no_short_builderData_swap {Data : Type} {left right : Data} (h : left ≠ right) :
    ¬ BuilderDataMove (left, right) (right, left) ∧
    ¬ ∃ middle, BuilderDataMove (left, right) middle ∧ BuilderDataMove middle (right, left) := by
  constructor
  · intro hs
    rcases hs with ⟨hq, _, _⟩ | ⟨hq, _, _⟩
    · exact h hq
    · exact h hq.symm
  · rintro ⟨⟨x, y⟩, hs, ht⟩
    rcases hs with ⟨hy, _, hxR⟩ | ⟨hx, hyL, _⟩
    · rcases ht with ⟨hL, _, _⟩ | ⟨hR, _, _⟩
      · exact h (hL.trans hy)
      · exact hxR hR.symm
    · rcases ht with ⟨hL, _, _⟩ | ⟨hR, _, _⟩
      · exact hyL hL.symm
      · exact h (hx.symm.trans hR.symm)

private theorem builderData_move_of_two_rows {preset : Preset} {fork : Fork}
    {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    {left right nextLeft nextRight : BuilderPQRegistration}
    (before : (state.builderPqRegistrations heze).data = #[left, right])
    (later : (after.builderPqRegistrations heze).data = #[nextLeft, nextRight])
    (step : processBuilderPqRegistrationRequest state heze request = .ok after) :
    (nextLeft.pqData, nextRight.pqData) = (left.pqData, right.pqData) ∨
      BuilderDataMove (left.pqData, right.pqData) (nextLeft.pqData, nextRight.pqData) := by
  let row : BuilderPQRegistration := ⟨request.builderPubkey, request.pqData⟩
  have update :
      (after.builderPqRegistrations heze).data = (state.builderPqRegistrations heze).data ∨
      ((state.builderPqRegistrations heze).data.any (·.pqData == request.pqData) = false ∧
        ((∃ slot : Fin (state.builderPqRegistrations heze).data.size,
          (after.builderPqRegistrations heze).data =
            (state.builderPqRegistrations heze).data.set slot row) ∨
          (after.builderPqRegistrations heze).data =
            (state.builderPqRegistrations heze).data.push row)) := by
    rcases processBuilderPqRegistrationRequest_cases step with
      rfl | ⟨free, rfl | ⟨slot, _, rfl⟩⟩
    · exact .inl rfl
    · exact .inr ⟨free, .inr rfl⟩
    · exact .inr ⟨free, .inl ⟨slot, rfl⟩⟩
  rcases update with same | ⟨notUsed, write | append⟩
  · rw [before, later] at same
    have rows := congrArg Array.toList same
    change [nextLeft, nextRight] = [left, right] at rows
    rw [(List.cons.inj rows).1, (List.cons.inj (List.cons.inj rows).2).1]
    exact .inl rfl
  · rw [before] at notUsed
    have hl : request.pqData ≠ left.pqData := by
      intro e
      simp [e] at notUsed
    have hr : request.pqData ≠ right.pqData := by
      intro e
      simp [e] at notUsed
    have write' : ∃ index : Fin (#[left, right] : Array BuilderPQRegistration).size,
        #[nextLeft, nextRight] = (#[left, right] : Array BuilderPQRegistration).set index row := by
      rw [← later]
      have transport := congrArg (fun rows : Array BuilderPQRegistration =>
        ∃ index : Fin rows.size,
          (after.builderPqRegistrations heze).data = rows.set index row) before
      exact Eq.mp transport write
    obtain ⟨index, hw⟩ := write'
    have rows := congrArg Array.toList hw
    have bound : index.val < 2 := index.isLt
    have slots : index = 0 ∨ index = 1 := by
      rcases (show index.val = 0 ∨ index.val = 1 by omega) with zero | one
      · exact .inl (Fin.ext zero)
      · exact .inr (Fin.ext one)
    rcases slots with rfl | rfl
    · change [nextLeft, nextRight] = [row, right] at rows
      rw [(List.cons.inj rows).1, (List.cons.inj (List.cons.inj rows).2).1]
      exact .inr (.inl ⟨rfl, hl, hr⟩)
    · change [nextLeft, nextRight] = [left, row] at rows
      rw [(List.cons.inj rows).1, (List.cons.inj (List.cons.inj rows).2).1]
      exact .inr (.inr ⟨rfl, hl, hr⟩)
  · rw [before, later] at append
    have counts := congrArg Array.size append
    simp at counts

/-- Two successful requests cannot swap distinct PQ data while keeping exactly two rows. -/
theorem processBuilderPqRegistrationRequest_ne_swap_of_two {preset : Preset} {fork : Fork}
    {state mid after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {request₁ request₂ : BuilderPQRegistrationRequest}
    {left right middleLeft middleRight nextLeft nextRight : BuilderPQRegistration}
    (hDistinct : left.pqData ≠ right.pqData)
    (before : (state.builderPqRegistrations heze).data = #[left, right])
    (middle : (mid.builderPqRegistrations heze).data = #[middleLeft, middleRight])
    (later : (after.builderPqRegistrations heze).data = #[nextLeft, nextRight])
    (step₁ : processBuilderPqRegistrationRequest state heze request₁ = .ok mid)
    (step₂ : processBuilderPqRegistrationRequest mid heze request₂ = .ok after) :
    (nextLeft.pqData, nextRight.pqData) ≠ (right.pqData, left.pqData) := by
  have h := no_short_builderData_swap hDistinct
  have m := builderData_move_of_two_rows before middle step₁
  have t := builderData_move_of_two_rows middle later step₂
  intro swap
  rw [swap] at t
  rcases m with hm | hm
  · rw [hm] at t
    rcases t with same | t
    · exact hDistinct (congrArg Prod.snd same)
    · exact h.1 t
  · rcases t with same | t
    · rw [← same] at hm
      exact h.1 hm
    · exact h.2 ⟨_, hm, t⟩

end EthLib.Consensus
