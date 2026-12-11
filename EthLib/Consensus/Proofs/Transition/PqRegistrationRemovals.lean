module

public import EthLib.Consensus.Transition.ParentPayload

/-!
# Proofs: the removals of PQ registrations

A removal of a PQ registration moves the last registration into its place, as a list.

From PQ the state has no registrations.

So a removal, and the registration requests of a payload, leave it as it is.

The count of the requests that PQ adds, at every fork.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- Removing the first element that passes, as a list: the last element takes its place.

The elements before it stay, and the elements after it follow the last one, in order.

A list in which no element passes stays the same. -/
theorem swapRemoveFirst_toList {α : Type} (xs : Array α) (test : α → Bool) :
    (swapRemoveFirst xs test).toList =
      match xs.toList.findIdx? test with
      | some i => xs.toList.take i ++ (xs.toList.drop (i + 1)).rotateRight 1
      | none => xs.toList := by
  rcases xs with ⟨l⟩
  unfold swapRemoveFirst
  split
  · rename_i found hfound
    obtain ⟨hit, before⟩ := Array.findFinIdx?_eq_some_iff.mp hfound
    have hidx : l.findIdx? test = some found.val := by
      rw [List.findIdx?_eq_some_iff_getElem]
      exact ⟨by simpa using found.isLt, by simpa using hit,
        fun j hj => by simpa using before ⟨j, by have := found.isLt; simp at this; omega⟩ hj⟩
    simp only [hidx]
    obtain ⟨i, hi⟩ := found
    simp only [List.size_toArray] at hi ⊢
    simp only [Array.toList_pop, Array.toList_set, List.getElem_toArray]
    -- Split the list at the found place.
    obtain ⟨l1, a, l2, rfl, hl1⟩ : ∃ l1 a l2, l = l1 ++ a :: l2 ∧ l1.length = i :=
      ⟨l.take i, l[i], l.drop (i + 1), by rw [← List.drop_eq_getElem_cons hi,
        List.take_append_drop], by simp; omega⟩
    subst hl1
    rcases List.eq_nil_or_concat l2 with rfl | ⟨l2', z, rfl⟩
    · simp [List.set_append_right]
    · simp [List.set_append_right, List.getElem_append_right]
      rw [← List.cons_append, List.dropLast_concat]
      rcases l2' with _ | ⟨b, rest⟩
      · simp [List.rotateRight]
      · simp [List.rotateRight, Nat.mod_eq_of_lt (show 1 < rest.length + 2 by omega)]
  · rename_i hnone
    have : l.findIdx? test = none := by
      rw [List.findIdx?_eq_none_iff]
      intro x mem
      simpa using Array.findFinIdx?_eq_none_iff.mp hnone x (by simpa using mem)
    simp [this]

/-- Removing the PQ registration of a validator: the last registration takes its place.

Only the list of validator registrations changes, at the forks that have it. -/
theorem removeValidatorPqRegistration_eq (state : BeaconState preset fork)
    (index : ValidatorIndex) :
    removeValidatorPqRegistration state index = { state with
      validatorPqRegistrations := fun heze =>
        ⟨(match (state.validatorPqRegistrations heze).data.toList.findIdx?
              ((·.validatorIndex == index) : ValidatorPQRegistration → Bool) with
            | some i => (state.validatorPqRegistrations heze).data.toList.take i ++
                ((state.validatorPqRegistrations heze).data.toList.drop (i + 1)).rotateRight 1
            | none => (state.validatorPqRegistrations heze).data.toList).toArray⟩ } := by
  unfold removeValidatorPqRegistration
  congr 1
  funext heze
  rw [← swapRemoveFirst_toList, Array.toArray_toList]

/-- From PQ, removing the PQ registration of a validator changes nothing. -/
theorem removeValidatorPqRegistration_of_pq (pq : .pq ≤ fork) (state : BeaconState preset fork)
    (index : ValidatorIndex) : removeValidatorPqRegistration state index = state := by
  cases state
  unfold removeValidatorPqRegistration
  congr 1
  funext during
  exact absurd (Nat.lt_of_lt_of_le during.2 pq) (Nat.lt_irrefl _)

/-- Removing the PQ registration of a builder key: the last registration takes its place.

Only the list of builder registrations changes, at the forks that have it. -/
theorem removeBuilderPqRegistration_eq (state : BeaconState preset fork)
    (builderPubkey : Cryptography.Bls.BLSPubkey) :
    removeBuilderPqRegistration state builderPubkey = { state with
      builderPqRegistrations := fun heze =>
        ⟨(match (state.builderPqRegistrations heze).data.toList.findIdx?
              ((·.builderPubkey == builderPubkey) : BuilderPQRegistration → Bool) with
            | some i => (state.builderPqRegistrations heze).data.toList.take i ++
                ((state.builderPqRegistrations heze).data.toList.drop (i + 1)).rotateRight 1
            | none => (state.builderPqRegistrations heze).data.toList).toArray⟩ } := by
  unfold removeBuilderPqRegistration
  congr 1
  funext heze
  rw [← swapRemoveFirst_toList, Array.toArray_toList]

/-- From PQ, the PQ registration requests of a payload change nothing. -/
theorem processParentPqRegistrations_of_pq (pq : .pq ≤ fork) (state : BeaconState preset fork)
    (requests : ExecutionRequests preset fork) :
    processParentPqRegistrations state requests = .ok state := by
  have notHeze : ¬(Fork.hegota ≤ fork ∧ fork < .pq) :=
    fun heze => absurd (Nat.lt_of_lt_of_le heze.2 pq) (Nat.lt_irrefl _)
  simp only [processParentPqRegistrations, notHeze, ↓reduceDIte]
  rfl

/-- From PQ, the requests that PQ adds are the preregistrations and the voluntary exits. -/
theorem ExecutionRequests.pqOnlyCount_of_pq (pq : .pq ≤ fork)
    (requests : ExecutionRequests preset fork) :
    requests.pqOnlyCount = (requests.validatorPreregistrations pq).data.size +
      (requests.builderPreregistrations pq).data.size + (requests.voluntaryExits pq).data.size := by
  simp only [ExecutionRequests.pqOnlyCount, pq, ↓reduceDIte]

/-- Before PQ, no request that PQ adds is counted. -/
theorem ExecutionRequests.pqOnlyCount_of_lt_pq (early : fork < .pq)
    (requests : ExecutionRequests preset fork) : requests.pqOnlyCount = 0 := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [ExecutionRequests.pqOnlyCount, notPq, ↓reduceDIte]

end EthLib.Consensus
