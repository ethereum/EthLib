module

public import EthLib.Consensus.Transition.ParentPayload
public import EthLib.Consensus.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# Proofs: permutation invariance for validator PQ key refreshes

An authorized refresh batch for distinct occupied positions and fresh keys is order independent.

Each permutation produces the same beacon state with the requested key data at each position.

The parent payload registration step is unchanged when its builder requests are held fixed.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Base.Uint64

variable {preset : Preset} {fork : Base.Fork}

private abbrev Refresh := Nat × ValidatorIndex × ValidatorPQRegistrationRequest

private def refreshAuthorized (s : BeaconState preset fork) (item : Refresh) : Prop :=
  ∃ p : Fin s.validators.data.size,
    findValidatorByPubkey s item.2.2.validatorPubkey = some p ∧
    liftAccessor (liftArith (ofNatChecked p.val)) = .ok item.2.1 ∧
    (s.validators.data[p.val]'p.isLt).exitEpoch = FAR_FUTURE_EPOCH ∧
    hasExecutionWithdrawalCredential (s.validators.data[p.val]'p.isLt) = true ∧
    credentialAddress (s.validators.data[p.val]'p.isLt).withdrawalCredentials =
      item.2.2.sourceAddress

private def refreshReady (s : BeaconState preset fork) (forkRange : .hegota ≤ fork ∧ fork < .pq)
    (item : Refresh) : Prop :=
  refreshAuthorized s item ∧
    (s.validatorPqRegistrations forkRange).data.findIdx?
      (·.validatorIndex == item.2.1) = some item.1 ∧
    ∀ entry ∈ (s.validatorPqRegistrations forkRange).data,
      pqKey entry.pqData ≠ pqKey item.2.2.pqData

private def refreshReplace (s : BeaconState preset fork)
    (forkRange : .hegota ≤ fork ∧ fork < .pq) (item : Refresh) : BeaconState preset fork :=
  { s with validatorPqRegistrations := fun _ =>
    ⟨(s.validatorPqRegistrations forkRange).data.setIfInBounds item.1
      ⟨item.2.1, item.2.2.pqData⟩⟩ }

private theorem refreshReplace_of_ready {s : BeaconState preset fork}
    {forkRange : .hegota ≤ fork ∧ fork < .pq} {item : Refresh}
    (h : refreshReady s forkRange item) :
    processValidatorPqRegistrationRequest s forkRange item.2.2 =
      .ok (refreshReplace s forkRange item) := by
  obtain ⟨⟨p, found, cast, live, execCred, owner⟩, selected, fresh⟩ := h
  rw [Array.findIdx?_eq_map_findFinIdx?_val, Option.map_eq_some_iff] at selected
  obtain ⟨position, hit, index⟩ := selected
  have unused : ((s.validatorPqRegistrations forkRange).data.any fun registration =>
      registration.validatorIndex != item.2.1 &&
        pqKey registration.pqData == pqKey item.2.2.pqData) = false := by
    rw [Bool.eq_false_iff, ← Array.any_toList]
    intro anyMatch
    obtain ⟨entry, member, same⟩ := List.any_eq_true.mp anyMatch
    exact fresh entry (by simpa using member) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp same).2)
  have bound : item.1 < (s.validatorPqRegistrations forkRange).data.size :=
    index ▸ position.isLt
  unfold processValidatorPqRegistrationRequest
  simp [found, cast, live, execCred, owner, unused, hit, refreshReplace, index,
    Array.setIfInBounds, bound, bind, Except.bind, pure]
  rfl

private theorem indices_after_refreshReplace {s : BeaconState preset fork}
    {forkRange : .hegota ≤ fork ∧ fork < .pq} {item : Refresh}
    (h : refreshReady s forkRange item) :
    ((refreshReplace s forkRange item).validatorPqRegistrations forkRange).data.map
      ValidatorPQRegistration.validatorIndex =
    (s.validatorPqRegistrations forkRange).data.map ValidatorPQRegistration.validatorIndex := by
  have selected := h.2.1
  rw [Array.findIdx?_eq_some_iff_getElem] at selected
  obtain ⟨bound, selected, _⟩ := selected
  simp only [refreshReplace, Array.map_setIfInBounds]
  apply Array.ext_getElem?
  intro k
  by_cases hk : k = item.1
  · subst k
    have atIndex := beq_iff_eq.mp selected
    simp [bound, atIndex]
  · simp [Ne.symm hk]

private def refreshIndependent (a b : Refresh) : Prop :=
  a.1 ≠ b.1 ∧ pqKey a.2.2.pqData ≠ pqKey b.2.2.pqData

private theorem refreshIndependent_symm {a b : Refresh} (h : refreshIndependent a b) :
    refreshIndependent b a :=
  ⟨Ne.symm h.1, Ne.symm h.2⟩

private theorem refreshReady_after_replace {s : BeaconState preset fork}
    {forkRange : .hegota ≤ fork ∧ fork < .pq} {a b : Refresh}
    (ha : refreshReady s forkRange a) (hb : refreshReady s forkRange b)
    (apart : refreshIndependent a b) :
    refreshReady (refreshReplace s forkRange a) forkRange b := by
  refine ⟨hb.1, ?_, ?_⟩
  · have same := congrArg
      (fun indices : Array ValidatorIndex => indices.findIdx? (· == b.2.1))
      (indices_after_refreshReplace ha)
    simpa only [Array.findIdx?_map, Function.comp_def, hb.2.1] using same
  · intro entry member
    change entry ∈ (s.validatorPqRegistrations forkRange).data.setIfInBounds a.1
      ⟨a.2.1, a.2.2.pqData⟩ at member
    rcases Array.mem_or_eq_of_mem_setIfInBounds member with old | new
    · exact hb.2.2 entry old
    · cases new
      exact apart.2

private theorem refreshReplace_comm {s : BeaconState preset fork}
    {forkRange : .hegota ≤ fork ∧ fork < .pq} {a b : Refresh} (apart : refreshIndependent a b) :
    refreshReplace (refreshReplace s forkRange a) forkRange b =
      refreshReplace (refreshReplace s forkRange b) forkRange a := by
  unfold refreshReplace
  have arrays := Array.setIfInBounds_comm
    (xs := (s.validatorPqRegistrations forkRange).data)
    (a := (⟨a.2.1, a.2.2.pqData⟩ : ValidatorPQRegistration))
    (b := (⟨b.2.1, b.2.2.pqData⟩ : ValidatorPQRegistration)) apart.1
  simp only [arrays]

private theorem refreshReady_tail {s : BeaconState preset fork}
    {forkRange : .hegota ≤ fork ∧ fork < .pq} {item : Refresh} {rest : List Refresh}
    (valid : ∀ a ∈ item :: rest, refreshReady s forkRange a)
    (apart : (item :: rest).Pairwise refreshIndependent) :
    ∀ a ∈ rest, refreshReady (refreshReplace s forkRange item) forkRange a := by
  intro a mem
  exact refreshReady_after_replace
    (valid item List.mem_cons_self) (valid a (List.mem_cons_of_mem _ mem))
    ((List.pairwise_cons.mp apart).1 a mem)

private def refreshRun (forkRange : .hegota ≤ fork ∧ fork < .pq)
    (schedule : List Refresh) (s : BeaconState preset fork) :
    Except TransitionError (BeaconState preset fork) :=
  (schedule.map fun a => a.2.2).foldlM
    (fun t request => processValidatorPqRegistrationRequest t forkRange request) s

private theorem refreshRun_cons {s : BeaconState preset fork}
    {forkRange : .hegota ≤ fork ∧ fork < .pq} {item : Refresh} {rest : List Refresh}
    (valid : refreshReady s forkRange item) :
    refreshRun forkRange (item :: rest) s =
      refreshRun forkRange rest (refreshReplace s forkRange item) := by
  simp only [refreshRun, List.map_cons, List.foldlM, bind, Except.bind,
    refreshReplace_of_ready valid]

private theorem refreshRun_succeeds {forkRange : .hegota ≤ fork ∧ fork < .pq}
    (schedule : List Refresh) (s : BeaconState preset fork)
    (valid : ∀ a ∈ schedule, refreshReady s forkRange a)
    (apart : schedule.Pairwise refreshIndependent) :
    ∃ after, refreshRun forkRange schedule s = .ok after := by
  induction schedule generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons item rest ih =>
    rw [refreshRun_cons (valid item List.mem_cons_self)]
    exact ih _ (refreshReady_tail valid apart) (List.pairwise_cons.mp apart).2

private theorem refreshRun_untouched {forkRange : .hegota ≤ fork ∧ fork < .pq}
    {schedule : List Refresh} {s after : BeaconState preset fork} {i : Nat}
    (valid : ∀ a ∈ schedule, refreshReady s forkRange a)
    (apart : schedule.Pairwise refreshIndependent)
    (untouched : ∀ a ∈ schedule, a.1 ≠ i) (finished : refreshRun forkRange schedule s = .ok after) :
    (after.validatorPqRegistrations forkRange).data[i]? =
      (s.validatorPqRegistrations forkRange).data[i]? := by
  induction schedule generalizing s with
  | nil =>
    have same : s = after := Except.ok.inj finished
    rw [same]
  | cons a rest ih =>
    rw [refreshRun_cons (valid a List.mem_cons_self)] at finished
    rw [ih (refreshReady_tail valid apart) (List.pairwise_cons.mp apart).2
      (fun b mem => untouched b (List.mem_cons_of_mem _ mem)) finished]
    simp [refreshReplace, untouched a List.mem_cons_self]

private theorem refreshRun_writes {forkRange : .hegota ≤ fork ∧ fork < .pq}
    {schedule : List Refresh} {s after : BeaconState preset fork}
    (valid : ∀ a ∈ schedule, refreshReady s forkRange a)
    (apart : schedule.Pairwise refreshIndependent)
    (finished : refreshRun forkRange schedule s = .ok after) :
    ∀ a ∈ schedule, (after.validatorPqRegistrations forkRange).data[a.1]? =
      some ⟨a.2.1, a.2.2.pqData⟩ := by
  induction schedule generalizing s with
  | nil => simp
  | cons a rest ih =>
    have ha := valid a List.mem_cons_self
    have tail := refreshReady_tail valid apart
    have ⟨different, tailApart⟩ := List.pairwise_cons.mp apart
    rw [refreshRun_cons ha] at finished
    intro b mem
    rcases List.mem_cons.mp mem with rfl | tailMem
    · rw [refreshRun_untouched tail tailApart (fun c hc => Ne.symm (different c hc).1) finished]
      have ⟨inside, _, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp ha.2.1
      simp [refreshReplace, inside]
    · exact ih tail tailApart finished b tailMem

private theorem refreshRun_perm {forkRange : .hegota ≤ fork ∧ fork < .pq}
    {schedule reordered : List Refresh} (perm : schedule.Perm reordered)
    (s : BeaconState preset fork)
    (valid : ∀ a ∈ schedule, refreshReady s forkRange a)
    (apart : schedule.Pairwise refreshIndependent) :
    refreshRun forkRange schedule s = refreshRun forkRange reordered s := by
  induction perm generalizing s with
  | nil => rfl
  | cons item perm ih =>
    have h := valid item List.mem_cons_self
    rw [refreshRun_cons h, refreshRun_cons h]
    exact ih _ (refreshReady_tail valid apart) (List.pairwise_cons.mp apart).2
  | swap a b rest =>
    have hb := valid b List.mem_cons_self
    have ha := valid a (by simp)
    have distinct : refreshIndependent b a := (List.pairwise_cons.mp apart).1 a List.mem_cons_self
    rw [refreshRun_cons hb, refreshRun_cons ha,
      refreshRun_cons (refreshReady_after_replace hb ha distinct),
      refreshRun_cons (refreshReady_after_replace ha hb (refreshIndependent_symm distinct)),
      refreshReplace_comm distinct]
  | trans first _ ihFirst ihSecond =>
    exact (ihFirst s valid apart).trans
      (ihSecond s (fun a mem => valid a (first.mem_iff.mpr mem))
        ((first.pairwise_iff refreshIndependent_symm).mp apart))

/-- An authorized refresh batch for distinct occupied positions and fresh keys is order independent.

Each permutation writes the requested data at the specified positions in one common beacon state.

The parent payload registration result is unchanged when its builder requests are held fixed. -/
theorem validatorPqRegistration_refresh_permutation
    (s : BeaconState preset fork) (forkRange : .hegota ≤ fork ∧ fork < .pq)
    (schedule reordered : List (Nat × ValidatorIndex × ValidatorPQRegistrationRequest))
    (perm : schedule.Perm reordered)
    (distinct : schedule.Pairwise fun a b =>
      a.1 ≠ b.1 ∧ pqKey a.2.2.pqData ≠ pqKey b.2.2.pqData)
    (owners : ∀ a ∈ schedule, ∃ p : Fin s.validators.data.size,
      findValidatorByPubkey s a.2.2.validatorPubkey = some p ∧
      liftAccessor (liftArith (ofNatChecked p.val)) = .ok a.2.1 ∧
      (s.validators.data[p.val]'p.isLt).exitEpoch = FAR_FUTURE_EPOCH ∧
      hasExecutionWithdrawalCredential (s.validators.data[p.val]'p.isLt) = true ∧
      credentialAddress (s.validators.data[p.val]'p.isLt).withdrawalCredentials =
        a.2.2.sourceAddress)
    (positions : ∀ a ∈ schedule, (s.validatorPqRegistrations forkRange).data.findIdx?
      (·.validatorIndex == a.2.1) = some a.1)
    (fresh : ∀ a ∈ schedule, ∀ entry ∈ (s.validatorPqRegistrations forkRange).data,
      pqKey entry.pqData ≠ pqKey a.2.2.pqData)
    (hbound : schedule.length ≤
      preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) :
    (∃ after : BeaconState preset fork,
        (schedule.map fun a => a.2.2).foldlM
          (fun t r => processValidatorPqRegistrationRequest t forkRange r) s = .ok after ∧
        (reordered.map fun a => a.2.2).foldlM
          (fun t r => processValidatorPqRegistrationRequest t forkRange r) s = .ok after ∧
        ∀ a ∈ schedule, (after.validatorPqRegistrations forkRange).data[a.1]? =
          some ⟨a.2.1, a.2.2.pqData⟩) ∧
    (∀ payload : ExecutionRequests preset fork,
      processParentPqRegistrations s
        { payload with
          validatorPqRegistrations := fun _ =>
            ⟨(schedule.map (·.2.2)).toArray, by simpa using hbound⟩ } =
      processParentPqRegistrations s
        { payload with
          validatorPqRegistrations := fun _ =>
            ⟨(reordered.map (·.2.2)).toArray, by simpa [perm.length_eq] using hbound⟩ }) := by
  have valid : ∀ a ∈ schedule, refreshReady s forkRange a :=
    fun a mem => ⟨owners a mem, positions a mem, fresh a mem⟩
  have same := refreshRun_perm perm s valid distinct
  obtain ⟨after, result⟩ := refreshRun_succeeds schedule s valid distinct
  refine ⟨⟨after, result, same.symm.trans result, refreshRun_writes valid distinct result⟩, ?_⟩
  intro payload
  unfold processParentPqRegistrations
  simp only [dite_eq_left forkRange, ← Array.foldlM_toList]
  exact congrArg (fun r => r >>= fun t =>
    (payload.builderPqRegistrations forkRange.1).data.toList.foldlM
      (fun t r => processBuilderPqRegistrationRequest t forkRange r) t) same

end EthLib.Consensus
